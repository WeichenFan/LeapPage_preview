# LeapSim

[Explore the interactive preview](https://weichenfan.github.io/LeapPage_preview/) · [LeapSim repository](https://github.com/WeichenFan/LeapSim)

Replay six decisions, explore 50 physics tasks and follow a wave through a model crystal. The page runs in a browser and reads recorded simulations. A WebGL 2 context enables interactive mission playback.

## Run locally

Serve this directory over HTTP and open [localhost on port 8000](http://localhost:8000/).

```sh
python3 -m http.server 8000 --bind 127.0.0.1
```

## Credits

LeapSim Team created the Gate, Worlds, Grains and Dawn stills. The flight reconstruction uses [NASA/JPL Horizons](https://ssd.jpl.nasa.gov/horizons/). The crystal example uses [MDAnalysis](https://www.mdanalysis.org/citations/). The [methods](https://weichenfan.github.io/LeapPage_preview/#limits) describe the checks and their scope. The bundled fonts retain their SIL Open Font License texts in `static/fonts`.
