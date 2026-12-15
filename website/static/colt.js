(() => {
  const panel = document.getElementById("colt-filters");
  const search = panel.querySelector("input");
  const area = panel.querySelector("select");
  const cards = Array.from(document.querySelectorAll("[data-colt-area]"));
  function filter() {
    const term = search.value.trim().toLowerCase();
    let visible = 0;
    for (const card of cards) {
      card.hidden = (area.value && area.value !== card.dataset.coltArea)
        || !card.textContent.toLowerCase().includes(term);
      if (!card.hidden) visible++;
    }
    panel.querySelector("output").textContent = visible + " of " + cards.length + " questions";
  }
  function reset() {
    search.value = area.value = "";
    filter();
  }
  panel.hidden = false;
  search.addEventListener("input", filter);
  area.addEventListener("change", filter);
  panel.querySelector("button").addEventListener("click", reset);
  window.addEventListener("hashchange", () => {
    const target = document.getElementById(location.hash.slice(1));
    if (target && cards.includes(target) && target.hidden) {
      reset();
      target.scrollIntoView();
    }
  });
  filter();
})();
