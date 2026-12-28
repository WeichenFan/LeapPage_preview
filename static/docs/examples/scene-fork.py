from leansim.agentic import Add, Preview

scene = Preview(seed=4)
base = scene.read()
a, b = scene.fork(base.token, 2)
box = Add("marker", (0.3, 0.4, 0.1))
a.edit([box], expect=a.read().token, key="add-marker")
for item in (scene, a, b):
    print(len(item.read().objects))