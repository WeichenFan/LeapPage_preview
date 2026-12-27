const $ = (id) => document.getElementById(id);

// Text settles once when it comes into view.
if ("IntersectionObserver" in window) {
  document.documentElement.classList.add("js");
  const seen = new IntersectionObserver((entries) => {
    for (const e of entries) if (e.isIntersecting) { e.target.classList.add("seen"); seen.unobserve(e.target); }
  }, { rootMargin: "0px 0px -8% 0px" });
  document.querySelectorAll(".rise").forEach((el) => seen.observe(el));

  // Films load shortly before they are needed and play only while visible.
  if (!matchMedia("(prefers-reduced-motion: reduce)").matches) {
    const films = new IntersectionObserver((entries) => {
      for (const { target: v, isIntersecting } of entries) {
        if (isIntersecting) { if (!v.src) v.src = v.dataset.src; v.play().catch(() => {}); } else if (v.src) v.pause();
      }
    }, { rootMargin: "25% 0px" });
    document.querySelectorAll("video[data-src]").forEach((v) => films.observe(v));
  }
}
