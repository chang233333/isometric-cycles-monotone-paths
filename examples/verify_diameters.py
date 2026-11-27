"""Enumerate the flip graphs of the sharp prism, wedge and tetrahedron examples."""
from collections import deque


def boundary_chains(face, height):
    low = min(range(len(face)), key=lambda i: height[face[i]])
    top = max(face, key=height.__getitem__)
    chains = []
    for increment in (1, -1):
        pos, path = low, [face[low]]
        while path[-1] != top:
            pos = (pos + increment) % len(face)
            path.append(face[pos])
        assert all(height[u] < height[v] for u, v in zip(path, path[1:]))
        chains.append(tuple(path))
    return chains


def flip_graph(faces, height):
    successors = {v: set() for v in height}
    for face in faces:
        for u, v in zip(face, face[1:] + face[:1]):
            assert height[u] != height[v]
            a, b = sorted((u, v), key=height.__getitem__)
            successors[a].add(b)
    source = min(height, key=height.__getitem__)
    sink = max(height, key=height.__getitem__)
    paths = {}

    def visit(path):
        if path[-1] == sink:
            paths[path] = set()
        for v in successors[path[-1]]:
            visit(path + (v,))

    visit((source,))
    for face in faces:
        first, second = boundary_chains(face, height)
        for path, neighbors in paths.items():
            for old, new in ((first, second), (second, first)):
                if old[0] in path:
                    i = path.index(old[0])
                    if path[i:i+len(old)] == old:
                        other = path[:i] + new + path[i+len(old):]
                        assert other in paths
                        neighbors.add(other)
    return paths


def prism_or_wedge(k, wedge):
    def vertex(i, layer):
        return (i, 0 if wedge and i == 0 else layer)

    lo = [vertex(i, 0) for i in range(k)]
    hi = [vertex(i, 1) for i in range(k)]
    faces = [lo, hi]
    for i in range(k):
        j = (i+1) % k
        faces.append(list(dict.fromkeys([lo[i], lo[j], hi[j], hi[i]])))
    height = {(i, layer): (k+1)*i + layer*(i if wedge else 1)
              for i, layer in set(lo+hi)}
    return faces, height


def check(faces, height):
    graph = flip_graph(faces, height)
    assert len(graph) == len(faces) and all(len(ns) == 2 for ns in graph.values())
    largest = 0
    for start in graph:
        dist, queue = {start: 0}, deque([start])
        while queue:
            u = queue.popleft()
            for v in graph[u]:
                if v not in dist:
                    dist[v] = dist[u]+1
                    queue.append(v)
        assert len(dist) == len(graph)
        largest = max(largest, max(dist.values()))
    assert largest == (len(height)+5)//4
    return len(height), len(faces), largest


if __name__ == "__main__":
    tetra = [[0,1,2], [0,2,3], [0,1,3], [1,2,3]]
    rows = [check(tetra, {i: i for i in range(4)})]
    for k in range(3, 11):
        rows += [check(*prism_or_wedge(k, mode)) for mode in (True, False)]
    print("vertices  facets  diameter")
    for vertices, facets, diameter in sorted(rows):
        print(f"{vertices:8} {facets:7} {diameter:9}")
