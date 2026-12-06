import createDOMPurify from "dompurify";
import * as css from "css-tree";
import { parse, serialize, type DefaultTreeAdapterTypes } from "parse5";
import parseSrcset from "parse-srcset";
import type { SanitizeEmailHtmlOptions } from "@/app/(dashboard)/inbox/[messageId]/email-html-sanitizer-types";

type Options = SanitizeEmailHtmlOptions & {
	allowRemote?: boolean;
	reader?: boolean;
	editor?: boolean;
};

type MailDocument = { template: HTMLTemplateElement; rootTag: string; bodyTag: string; needsWrapper: boolean };
const nameOf = (name: string) => css.ident.decode(name).toLowerCase();
const BLOCKED_IMAGE = "data:image/gif;base64,R0lGODlhAQABAAD/ACwAAAAAAQABAAACADs=";
const RESOURCE_ATTRIBUTES = ["src", "background", "poster"];
const EDITOR_ATTRIBUTES = ["data-mailflare-src", "data-mailflare-background", "data-mailflare-poster", "data-mailflare-srcset", "data-mailflare-style", "data-mailflare-sheet"];

function outgoingScope(source: string): string {
	// Stable presentation names keep repeated signature generation comparable. These are
	// not a security boundary; reader containers always use fresh, unpredictable names.
	let hash = 2166136261;
	for (let index = 0; index < source.length; index++) hash = Math.imul(hash ^ source.charCodeAt(index), 16777619);
	return `outgoing${(hash >>> 0).toString(16)}`;
}

/** Parse without a browser DOM, then populate an inert template. No network is possible. */
function mailDocument(source: string, outgoing = false): MailDocument {
	// A document starting with <frameset> has no body; frames cannot be shown, so drop them.
	let parsed = parse(source);
	if (!parsed.childNodes.some((node) => "tagName" in node && node.tagName === "html") || /<frameset\b/i.test(source)) {
		parsed = parse(source.replace(/<\/?frame(?:set)?\b[^>]*>/gi, ""));
	}
	const html = parsed.childNodes.find((node): node is DefaultTreeAdapterTypes.Element => "tagName" in node && node.tagName === "html")!;
	const head = html.childNodes.find((node): node is DefaultTreeAdapterTypes.Element => "tagName" in node && node.tagName === "head")!;
	const body = html.childNodes.find((node): node is DefaultTreeAdapterTypes.Element => "tagName" in node && node.tagName === "body")!;
	// Fresh element names avoid collisions with mail classes/IDs and never define custom elements.
	const token = outgoing ? outgoingScope(source) : window.crypto.randomUUID().replaceAll("-", "");
	const rootTag = `mail-root-${token}`;
	const bodyTag = `mail-body-${token}`;
	html.tagName = html.nodeName = rootTag;
	body.tagName = body.nodeName = bodyTag;
	const headContent = head.childNodes.filter(node => "tagName" in node && ["style", "base"].includes(node.tagName));
	html.childNodes = [...headContent, body];
	for (const child of html.childNodes) child.parentNode = html;
	const template = document.createElement("template");
	template.innerHTML = serialize(parsed);
	return { template, rootTag, bodyTag, needsWrapper: !!html.attrs.length || !!body.attrs.length || headContent.some(node => "tagName" in node && node.tagName === "style") };
}

const SAFE_AT_RULES = new Set([
	"media", "supports", "font-face", "keyframes", "-webkit-keyframes", "layer",
	"container", "scope", "starting-style", "page", "property", "counter-style",
]);

/** Only remove unsupported syntax at its declaration/rule boundary, not an entire sheet. */
function transformCss(source: string, inline: boolean, resource: (value: string) => string | null, doc?: MailDocument, classScope = false, allowIndirect = false, onIndirect?: () => void): string {
	try {
		const ast = css.parse(source, {
			context: inline ? "declarationList" : "stylesheet",
			parseCustomProperty: true,
		});
		css.walk(ast, {
			enter(node, item, list) {
				const remove = () => { if (item && list) list.remove(item); };
				if (node.type === "Declaration") {
					if (["behavior", "-moz-binding"].includes(nameOf(node.property)) || css.find(node.value, child => child.type === "Raw")) {
						remove(); return css.walk.skip;
					}
				}
				if (node.type === "Rule" && css.find(node.prelude, child => child.type === "Raw")) {
					remove(); return css.walk.skip;
				}
				if (node.type === "Atrule") {
					const name = nameOf(node.name);
					if (!SAFE_AT_RULES.has(name) || (node.prelude && css.find(node.prelude, child => child.type === "Raw"))) {
						remove(); return css.walk.skip;
					}
					node.name = name;
				}
				if (node.type === "Raw") { remove(); return css.walk.skip; }
				if (node.type === "Selector" && css.find(node, child =>
					(child.type === "PseudoClassSelector" && ["host", "host-context"].includes(nameOf(child.name))) ||
					(child.type === "PseudoElementSelector" && ["slotted", "part"].includes(nameOf(child.name)))
				)) { remove(); return css.walk.skip; }
				if (node.type === "Function") {
					const name = nameOf(node.name);
					node.name = css.ident.encode(name);
					if (name === "expression") { remove(); return css.walk.skip; }
					if (["image", "image-set", "-webkit-image-set", "src"].includes(name)) {
						if (css.find(node, child => child.type === "Function" && ["var", "attr"].includes(nameOf(child.name)))) {
							onIndirect?.();
							if (!allowIndirect) {
								Object.assign(node, { type: "Url", value: BLOCKED_IMAGE });
								return css.walk.skip;
							}
						}
						node.children.forEach(child => {
							if (child.type === "String") child.value = resource(child.value) ?? BLOCKED_IMAGE;
						});
					}
					// Escaped url("...") can be represented as a generic Function by the parser.
					if (name === "url") {
						const first = node.children.first;
						const value = first?.type === "String" ? first.value : css.ident.decode(css.generate(node.children));
						Object.assign(node, { type: "Url", value: resource(value) ?? BLOCKED_IMAGE });
						return css.walk.skip;
					}
				}
				if (node.type === "Url") node.value = resource(node.value) ?? BLOCKED_IMAGE;
				if (doc && node.type === "TypeSelector") {
					const name = nameOf(node.name);
					if (name === "html" || name === "body") {
						if (classScope) doc.needsWrapper = true;
						Object.assign(node, {
						type: classScope ? "ClassSelector" : "TypeSelector", name: name === "html" ? doc.rootTag : doc.bodyTag,
					});
					}
				}
				if (doc && node.type === "PseudoClassSelector" && nameOf(node.name) === "root") {
					if (classScope) doc.needsWrapper = true;
					Object.assign(node, { type: classScope ? "ClassSelector" : "TypeSelector", name: doc.rootTag });
				}
			},
			leave(node, item, list) {
				if (node.type === "Rule" && node.prelude.type === "SelectorList" && node.prelude.children.isEmpty && item && list) list.remove(item);
			},
		});
		return css.generate(ast);
	} catch { return ""; }
}

function mapSrcset(source: string, resource: (value: string) => string | null): string {
	return parseSrcset(source).flatMap(candidate => {
		const url = resource(candidate.url);
		return url ? [`${url}${candidate.w ? ` ${candidate.w}w` : candidate.d !== undefined ? ` ${candidate.d}x` : ""}`] : [];
	}).join(", ");
}

function restoreEditorStyle(current: string, stored: string): string {
	try {
		const original = css.parse(decodeURIComponent(stored), { context: "declarationList", parseCustomProperty: true });
		const ast = css.parse(current, { context: "declarationList", parseCustomProperty: true });
		const originals = new Map<string, css.Declaration["value"]>();
		css.walk(original, node => { if (node.type === "Declaration") originals.set(node.property, node.value); });
		css.walk(ast, node => {
			if (node.type === "Declaration" && css.find(node.value, child => child.type === "Url" && child.value === BLOCKED_IMAGE)) {
				const value = originals.get(node.property);
				if (value) node.value = value;
			}
		});
		return css.generate(ast);
	} catch { return current; }
}

function legacyBodyStyles(element: HTMLDivElement) {
	const color = element.getAttribute("text");
	const background = element.getAttribute("bgcolor");
	const image = element.getAttribute("background");
	if (color && !element.style.color) element.style.color = color;
	if (background && !element.style.backgroundColor) element.style.backgroundColor = background;
	if (image && !element.style.backgroundImage) element.style.backgroundImage = `url(${JSON.stringify(image)})`;
	for (const [attribute, property] of [["topmargin", "margin-top"], ["bottommargin", "margin-bottom"], ["leftmargin", "margin-left"], ["rightmargin", "margin-right"]]) {
		const value = element.getAttribute(attribute);
		if (value && /^\d+$/.test(value) && !element.style.getPropertyValue(property)) element.style.setProperty(property, `${value}px`);
	}
}

export function resolveEmailCidUrls(source: string, urls: Map<string, string>): string {
	if (typeof document === "undefined" || !urls.size) return source;
	const doc = mailDocument(source);
	const resolve = (value: string) => {
		if (!/^cid:/i.test(value)) return value;
		const id = value.slice(4).replace(/^<|>$/g, "");
		try { return urls.get(id) ?? urls.get(decodeURIComponent(id)) ?? value; }
		catch { return urls.get(id) ?? value; }
	};
	for (const element of doc.template.content.querySelectorAll("*")) {
		for (const attr of RESOURCE_ATTRIBUTES) {
			if (element.hasAttribute(attr)) element.setAttribute(attr, resolve(element.getAttribute(attr)!));
		}
		if (element.hasAttribute("srcset")) element.setAttribute("srcset", mapSrcset(element.getAttribute("srcset")!, resolve));
		if (element.hasAttribute("style")) element.setAttribute("style", transformCss(element.getAttribute("style")!, true, resolve, undefined, false, true));
		if (element.tagName === "STYLE") element.textContent = transformCss(element.textContent ?? "", false, resolve, undefined, false, true);
	}
	// Return a document, not reader-specific containers. Its next consumer may be the sender.
	return restoreDocument(doc.template, doc, true);
}

function restoreDocument(template: HTMLTemplateElement, doc: MailDocument, full: boolean): string {
	const root = template.content.querySelector(doc.rootTag)!;
	const body = root.querySelector(doc.bodyTag)!;
	const headNodes = Array.from(root.querySelectorAll("style, base"));
	if (!full) return body.innerHTML;
	const html = document.createElement("html");
	const head = document.createElement("head");
	const bodyElement = document.createElement("body");
	for (const attribute of root.attributes) html.setAttribute(attribute.name, attribute.value);
	for (const attribute of body.attributes) bodyElement.setAttribute(attribute.name, attribute.value);
	for (const node of headNodes) head.appendChild(node);
	for (const child of Array.from(body.childNodes)) bodyElement.appendChild(child);
	html.appendChild(head);
	html.appendChild(bodyElement);
	return html.outerHTML;
}

/** Ordinary divs are portable in signatures and quoted fragments; no nested html/body tags. */
function outgoingFragment(template: HTMLTemplateElement, doc: MailDocument): string {
	const root = template.content.querySelector(doc.rootTag)!;
	const body = root.querySelector(doc.bodyTag)!;
	if (!doc.needsWrapper) return body.innerHTML;
	const convert = (element: Element, className: string) => {
		const replacement = document.createElement("div");
		for (const attribute of element.attributes) replacement.setAttribute(attribute.name, attribute.value);
		replacement.classList.add(className);
		for (const child of Array.from(element.childNodes)) replacement.appendChild(child);
		element.replaceWith(replacement);
	};
	convert(body, doc.bodyTag);
	convert(root, doc.rootTag);
	return template.innerHTML;
}

export function prepareEmailHtml(source: string, options: Options = {}) {
	const outgoing = !!options.forOutgoing && !options.editor;
	const doc = mailDocument(source, outgoing);
	const { template, rootTag, bodyTag } = doc;
	let hasRemote = false;
	const allowIndirect = !!options.allowRemote || outgoing;
	const markIndirect = () => { hasRemote = true; };
	const base = template.content.querySelector("base[href]")?.getAttribute("href");
	const resource = (value: string): string | null => {
		if (/^data:image\/(?:png|jpeg|gif|webp);base64,/i.test(value)) return value;
		if (!options.forOutgoing && /^\/api\/messages\/[^/]+\/attachments\/[^/?]+\?preview=1$/.test(value)) return value;
		if (value.startsWith("#")) return value;
		try {
			const url = new URL(value, base || "https://invalid.invalid/");
			if (!["http:", "https:"].includes(url.protocol) || url.hostname === "invalid.invalid") return null;
			hasRemote = true;
			return options.allowRemote || (options.forOutgoing && !options.editor) ? url.href : null;
		} catch { return null; }
	};
	const root = template.content.querySelector<HTMLDivElement>(rootTag)!;
	const body = template.content.querySelector<HTMLDivElement>(bodyTag)!;
	for (const placeholder of template.content.querySelectorAll("[data-mailflare-sheet]")) {
		try {
			const style = document.createElement("style");
			style.textContent = decodeURIComponent(placeholder.getAttribute("data-mailflare-sheet")!);
			placeholder.replaceWith(style);
		} catch { placeholder.remove(); }
	}
	legacyBodyStyles(body);
	const linkColor = body.getAttribute("link");
	if (linkColor && /^#[a-f\d]{3,8}$/i.test(linkColor)) {
		const style = document.createElement("style");
		style.textContent = `body a:link{color:${linkColor}}`;
		root.insertBefore(style, root.firstChild);
	}
	const editorHeadStyles = document.createDocumentFragment();
	for (const element of template.content.querySelectorAll("*")) {
		if (element.tagName === "STYLE") {
			if (options.editor) {
				// Keep a non-executable copy for sending; never install mail CSS into the editor document.
				const placeholder = document.createElement("span");
				placeholder.hidden = true;
				placeholder.setAttribute("data-mailflare-sheet", encodeURIComponent(transformCss(element.textContent ?? "", false, value => value, undefined, false, true)));
				if (element.parentElement === root) {
					editorHeadStyles.appendChild(placeholder);
					element.remove();
				} else element.replaceWith(placeholder);
				continue;
			}
			if (!options.reader && !options.forOutgoing) { element.remove(); continue; }
			element.textContent = transformCss(element.textContent ?? "", false, resource, options.reader || outgoing ? doc : undefined, outgoing, allowIndirect, markIndirect);
		}
		// Editor placeholders preserve source addresses without loading them. Validate again on send.
		for (const attr of [...RESOURCE_ATTRIBUTES, "srcset", "style"]) {
			const stored = element.getAttribute(`data-mailflare-${attr}`);
			if (stored !== null) element.setAttribute(attr, attr === "style" ? restoreEditorStyle(element.getAttribute("style") ?? "", stored) : stored);
			element.removeAttribute(`data-mailflare-${attr}`);
		}
		if (element.hasAttribute("style")) {
			const original = element.getAttribute("style")!;
			const safe = transformCss(original, true, resource, options.reader ? doc : undefined, false, allowIndirect, markIndirect);
			if (options.editor && original !== safe) element.setAttribute("data-mailflare-style", encodeURIComponent(transformCss(original, true, value => {
				try { const url = new URL(value); return ["http:", "https:"].includes(url.protocol) ? url.href : resource(value); }
				catch { return resource(value); }
			}, undefined, false, true)));
			element.setAttribute("style", safe);
		}
		for (const attr of RESOURCE_ATTRIBUTES) {
			if (!element.hasAttribute(attr)) continue;
			const original = element.getAttribute(attr)!;
			// Render the bundled institutional logo without loading remote content in the editor.
			// Preserve its public URL so exported emails stay compatible with mail clients.
			if (options.editor && element.tagName === "IMG" && attr === "src" && original === "https://quatroauroras.com.br/assets/quatro-auroras-email.png") {
				element.setAttribute("data-mailflare-src", original);
				element.setAttribute("src", "data:image/png;base64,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");
				continue;
			}
			const value = resource(original);
			if (value) element.setAttribute(attr, value);
			else {
				if (options.editor) element.setAttribute(`data-mailflare-${attr}`, original);
				element.removeAttribute(attr);
			}
		}
		if (element.hasAttribute("srcset")) {
			const original = element.getAttribute("srcset")!;
			const value = mapSrcset(original, resource);
			if (options.editor) element.setAttribute("data-mailflare-srcset", original);
			if (value) element.setAttribute("srcset", value); else element.removeAttribute("srcset");
		}
		if (element.tagName === "A" || element.tagName === "AREA") {
			const original = element.getAttribute("href") ?? "";
			if (original.startsWith("#")) {
				element.removeAttribute("target");
				element.removeAttribute("rel");
			} else {
				try {
					const href = new URL(original, base || "https://invalid.invalid/");
					if (!["https:", "http:", "mailto:", "tel:"].includes(href.protocol) || href.hostname === "invalid.invalid") element.removeAttribute("href");
					else element.setAttribute("href", href.href);
				} catch { element.removeAttribute("href"); }
				element.setAttribute("target", "_blank");
				element.setAttribute("rel", "noopener noreferrer");
			}
		}
		if (element.tagName === "AREA") element.setAttribute("referrerpolicy", "no-referrer");
		if (element.tagName === "IMG") {
			element.setAttribute("referrerpolicy", "no-referrer");
			element.setAttribute("loading", "lazy");
		}
	}
	if (options.editor) body.insertBefore(editorHeadStyles, body.firstChild);
	const purifier = createDOMPurify(window);
	const cleaned = purifier.sanitize(template.content, {
		USE_PROFILES: { html: true },
		ADD_TAGS: ["style", rootTag, bodyTag],
		ADD_ATTR: ["target", "loading", "referrerpolicy", ...(options.forOutgoing || options.editor ? ["data-mailflare-quote", "data-mailflare-signature"] : []), ...(options.editor ? EDITOR_ATTRIBUTES : [])],
		FORBID_TAGS: ["script", "iframe", "object", "embed", "form", "input", "button", "select", "textarea", "link", "base", "meta", "audio", "video", "source", "template"],
		FORBID_ATTR: ["is", "slot", "popover", "popovertarget", "popovertargetaction", "command", "commandfor", "interestfor"],
		ALLOW_DATA_ATTR: false,
		RETURN_DOM_FRAGMENT: true,
	});
	const result = document.createElement("template");
	result.content.append(cleaned);
	// Stable serialization keeps the editor from replacing its DOM just for attribute order.
	for (const element of result.content.querySelectorAll("*")) {
		const attributes = Array.from(element.attributes).sort((a, b) => a.name.localeCompare(b.name));
		for (const attribute of attributes) element.removeAttribute(attribute.name);
		for (const attribute of attributes) element.setAttribute(attribute.name, attribute.value);
	}
	// Metadata on a converted body element needs explicit preservation; DOMPurify may drop
	// obsolete body-only attributes, whose visual equivalents were translated above.
	const output = options.reader ? result.innerHTML : outgoing ? outgoingFragment(result, doc) : restoreDocument(result, doc, false);
	return { html: output, hasRemote, rootTag, bodyTag };
}

export function sanitizeEmailHtml(html: string | null, options: SanitizeEmailHtmlOptions = {}): string | null {
	if (!html || typeof window === "undefined") return null;
	return prepareEmailHtml(html, options).html;
}

export function sanitizeEditorHtml(html: string): string {
	return prepareEmailHtml(html, { editor: true }).html;
}
