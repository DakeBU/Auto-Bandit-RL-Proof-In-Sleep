/* Preserve direct question links while keeping the question list compact. */
(() => {
  const reveal = () => {
    let id;
    try { id = decodeURIComponent(location.hash.slice(1)); } catch { return; }
    const target = document.getElementById(id);
    if (!target?.closest('.bench-reader')) return;
    for (let node = target.parentElement; node; node = node.parentElement) {
      if (node.matches('details')) node.open = true;
    }
    requestAnimationFrame(() => target.scrollIntoView({block: 'start'}));
  };
  window.addEventListener('hashchange', reveal);
  reveal();

  // This open-book practice view is separate from the scored input bundles.
  const source = document.getElementById("practice-catalog");
  if (!source) return;
  const {catalog, edges} = JSON.parse(source.textContent);
  const names = Object.keys(catalog);
  const short = name => name.replace(/^BanditRLProof\./, "");
  const searchable = name => (name + " " + catalog[name]).toLowerCase();

  for (const box of document.querySelectorAll(".practice")) {
    const search = box.querySelector("input[type=search]");
    const filter = box.querySelector("input[type=checkbox]");
    const options = box.querySelector(".practice-options");
    const count = box.querySelector("[data-count]");
    const statement = box.querySelector(".practice-statement");
    const check = box.querySelector("[data-check]");
    const output = box.querySelector("output");
    const chosen = {goal: "", premise: ""};
    let role = "goal";

    function render() {
      const useGraph = role === "premise" && filter.checked;
      const pool = useGraph ? edges[chosen.goal] : names;
      const words = search.value.toLowerCase().trim().split(/\s+/);
      const hits = pool.filter(name => words.every(word => searchable(name).includes(word)));
      count.textContent = !pool.length ? "No direct references in this catalog. Try a different goal."
        : hits.length + " of " + pool.length + (useGraph ? " direct references" : " declarations") +
          " · Choose a " + role;
      options.replaceChildren();
      for (const name of hits) {
        const item = document.createElement("button");
        item.type = "button";
        item.textContent = short(name);
        item.dataset.name = name;
        item.setAttribute("aria-pressed", name === chosen[role]);
        item.addEventListener("click", () => {
          if (role === "goal" && chosen.goal !== name) chosen.premise = "";
          chosen[role] = name;
          output.textContent = "";
          selectRole("premise");
          box.querySelector('[data-role="premise"]').focus({preventScroll: true});
        });
        options.append(item);
      }
      options.scrollTop = 0;
    }

    function selectRole(next) {
      role = next;
      for (const button of box.querySelectorAll("[data-role]")) {
        const key = button.dataset.role;
        button.setAttribute("aria-pressed", key === role);
        button.disabled = key === "premise" && !chosen.goal;
        button.querySelector("span").textContent = short(chosen[key]) ||
          (key === "goal" ? "Choose a theorem" : "Choose a lemma");
      }
      filter.disabled = role !== "premise" || !chosen.goal;
      check.disabled = !chosen.goal || !chosen.premise;
      search.value = "";
      const current = chosen[role] || chosen.goal;
      statement.textContent = current ? catalog[current] : "";
      render();
    }
    for (const button of box.querySelectorAll("[data-role]")) {
      button.addEventListener("click", () => selectRole(button.dataset.role));
    }
    search.addEventListener("input", render);
    filter.addEventListener("change", () => {
      if (filter.checked && !edges[chosen.goal].includes(chosen.premise)) chosen.premise = "";
      output.textContent = "";
      selectRole("premise");
    });
    check.addEventListener("click", () => {
      output.textContent = chosen.goal !== box.dataset.goal
        ? "Recheck the conclusion. Does the theorem prove the whole claim?"
        : chosen.premise !== box.dataset.premise
          ? "The goal matches. Check which lemma handles the requested step."
          : "Both choices match the reference. Follow the proof links below to check why.";
    });
    selectRole(role);
    box.hidden = false;
  }
})();
