(() => {
  "use strict";
  const root = document.querySelector(".proof-finder");
  if (!root) return;
  const all = (sel) => [...root.querySelectorAll(sel)];
  const cards = new Map(all("article").map(card => [card.id, card]));
  const form = root.querySelector("form");
  const input = form.querySelector("input");
  const results = root.querySelector("#pf-results");
  const nodes = all(".pf-node");
  const ns = "http://www.w3.org/2000/svg";
  const current = (node, yes) => yes ? node.setAttribute("aria-current", "step") : node.removeAttribute("aria-current");

  // Draw the selected proof references only, using the actual wrapped label boxes.
  function draw(canvas) {
    if (!canvas.offsetWidth) return;
    const svg = canvas.querySelector("svg");
    const base = canvas.getBoundingClientRect();
    svg.replaceChildren();
    for (const parent of canvas.querySelectorAll(".pf-node")) {
      const top = parent.getBoundingClientRect();
      const x = top.left + top.width / 2 - base.left;
      const y = top.bottom - base.top;
      for (const id of parent.dataset.uses.split(" ").filter(Boolean)) {
        const child = nodes.find(a => a.hash === "#" + id);
        const bottom = child.getBoundingClientRect();
        const cx = bottom.left + bottom.width / 2 - base.left;
        const cy = bottom.top - base.top;
        const mid = (cy + y) / 2;
        const path = document.createElementNS(ns, "path");
        path.setAttribute("d", "M " + [cx,cy] + " C " + [cx,mid,x,mid,x,y+2] +
          " M " + [x-4,y+7] + " L " + [x,y+1,x+4,y+7]);
        if (parent.hasAttribute("aria-current")) path.classList.add("is-used");
        svg.append(path);
      }
    }
  }
  const resize = new ResizeObserver(entries => entries.forEach(entry => draw(entry.target)));
  all(".pf-canvas").forEach(canvas => resize.observe(canvas));

  function show(id, focus = false) {
    const card = cards.get(id) || cards.get("expectation");
    const route = card.dataset.route;
    all("[data-map]").forEach(map => { map.hidden = map.dataset.map !== route; });
    all("[data-topic]").forEach(tab => current(tab, tab.dataset.topic === route));
    cards.forEach(item => { item.hidden = item !== card; });
    const selected = nodes.find(a => a.hash === "#" + card.id);
    nodes.forEach(a => {
      current(a, a === selected);
      a.classList.toggle("is-premise", selected.dataset.uses.split(" ").includes(a.hash.slice(1)));
    });
    draw(selected.closest(".pf-canvas"));
    results.replaceChildren();
    if (focus) {
      card.focus({ preventScroll: true });
      const panel = card.closest("section");
      const target = panel.querySelector(".pf-layout").offsetWidth < 740 ? card : panel;
      target.scrollIntoView({block: "nearest"});
    }
  }

  function choose(id) {
    if (location.hash !== "#" + id) history.pushState(null, "", "#" + id);
    input.value = "";
    show(id, true);
  }
  root.addEventListener("click", e => {
    const link = e.target.closest("a");
    if (!link || e.ctrlKey || e.metaKey || e.altKey || e.shiftKey || !link.getAttribute("href").startsWith("#")) return;
    e.preventDefault();
    choose(link.hash.slice(1));
  });
  window.addEventListener("hashchange", () => show(location.hash.slice(1), true));

  const stop = new Set("i a an all any are can by do does for from give how in is my of on or the to when what where which why with".split(" "));
  const words = text => new Set(text.toLowerCase().split(/[^a-z0-9]+/).filter(w => w && !stop.has(w)));
  function search() {
    results.replaceChildren();
    const terms = [...words(input.value)];
    if (!terms.length) return;
    const hits = [...cards.values()].map(card => {
      const title = words(card.querySelector("h3").textContent);
      const tags = words(card.dataset.search);
      const score = terms.reduce((n, w) => n + (title.has(w) ? 3 : tags.has(w) ? 2 : 0), 0);
      return {card, score};
    }).filter(row => row.score > 0).sort((a, b) => b.score - a.score);
    if (!hits.length) {
      const link = document.createElement("a");
      link.textContent = "Search the full Lean Graph";
      link.href = "../lean-graph/index.html#explorer";
      results.append("No matching guided step. ", link);
    }
    for (const {card} of hits.slice(0, 4)) {
      const link = document.createElement("a");
      link.href = "#" + card.id;
      link.textContent = card.querySelector("h3").textContent;
      results.append(link);
    }
  }
  form.hidden = false;
  input.addEventListener("input", search);
  form.addEventListener("submit", e => {
    e.preventDefault();
    search();
    const first = results.querySelector("a");
    if (first) first.focus();
    if (first && cards.has(first.hash.slice(1))) choose(first.hash.slice(1));
  });
  show(location.hash.slice(1));
})();
