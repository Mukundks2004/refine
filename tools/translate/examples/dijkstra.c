#include <limits.h>

/* A zero matrix entry means no edge. The caller supplies n-element scratch arrays. */
unsigned shortest_path(const unsigned *edges, unsigned n, unsigned source,
                       unsigned target, unsigned *distance, unsigned *visited)
{
    for (unsigned i = 0; i < n; ++i) {
        distance[i] = UINT_MAX;
        visited[i] = 0;
    }
    distance[source] = 0;
    for (unsigned pass = 0; pass < n; ++pass) {
        unsigned best = UINT_MAX;
        unsigned u = n;
        for (unsigned i = 0; i < n; ++i) {
            if (!visited[i] && distance[i] < best) {
                best = distance[i];
                u = i;
            }
        }
        if (u == n)
            break;
        visited[u] = 1;
        for (unsigned v = 0; v < n; ++v) {
            unsigned weight = edges[u * n + v];
            if (weight && weight <= UINT_MAX - best && best + weight < distance[v])
                distance[v] = best + weight;
        }
    }
    return distance[target];
}
