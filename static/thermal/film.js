(() => {
  const section = document.getElementById('light-film')
  const box = section.querySelector('.light-picture')
  const film = section.querySelector('video')
  const button = section.querySelector('.play')
  const player = section.querySelector('.light-player')
  const full = section.querySelector('.light-full')
  const range = section.querySelector('input')
  const clock = section.querySelector('.light-time')
  const motion = matchMedia('(prefers-reduced-motion: reduce)')
  let wanted = !motion.matches && !navigator.connection?.saveData
  let inView = false
  const duration = () => Number.isFinite(film.duration) ? film.duration : 26
  const display = t => Math.floor(t / 60) + ':' + String(Math.floor(t % 60)).padStart(2,'0')
  const update = () => {
    const seconds = film.currentTime
    const length = duration()
    range.value = seconds / length * 1000
    range.style.setProperty('--current',range.value / 10 + '%')
    range.setAttribute('aria-valuetext',display(seconds) + ' of ' + display(length))
    clock.textContent = display(seconds) + ' / ' + display(length)
    button.setAttribute('aria-label',film.paused ? 'Play film' : 'Pause film')
    button.querySelector('path').setAttribute('d',film.paused ? 'M6 3L21 12L6 21Z' : 'M5 4H10V20H5ZM14 4H19V20H14Z')
  }
  function apply() {
    if (wanted && inView && !document.hidden && !document.querySelector('#exp-lab[open]')) {
      film.play().catch(() => update())
    } else film.pause()
    update()
  }
  function toggle() {
    wanted = film.paused
    if (wanted) inView = true
    apply()
  }
  button.onclick = toggle
  film.onclick = () => { if (!film.controls) toggle() }
  range.oninput = () => { film.currentTime = duration() * Number(range.value) / 1000 }
  for (const e of ['timeupdate','play','pause','loadedmetadata','seeked']) film.addEventListener(e,update)
  if (box.requestFullscreen || film.webkitEnterFullscreen) {
    full.hidden = false
    full.onclick = async () => {
      if (box.requestFullscreen) {
        try { await box.requestFullscreen() }
        catch { film.controls = true }
      } else film.webkitEnterFullscreen()
    }
  }
  document.addEventListener('fullscreenchange',() => { film.controls = document.fullscreenElement === box })
  document.addEventListener('visibilitychange',apply)
  motion.addEventListener('change',() => { if (motion.matches) { wanted = false; apply() } })
  new MutationObserver(apply).observe(document.getElementById('exp-lab'),{attributes:true, attributeFilter:['open']})
  film.addEventListener('error',() => { section.querySelector('details').open = true; film.controls = true })
  const observer = new IntersectionObserver(([entry]) => {
    inView = entry.intersectionRatio >= .35
    apply()
  },{threshold:[0,.35]})
  film.controls = false
  button.hidden = player.hidden = false
  observer.observe(box)
  update()
})()
