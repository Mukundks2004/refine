#include <stddef.h>

static void merge(int *a, int *scratch, int lo, int mid, int hi)
{
    int i = lo;
    int j = mid;
    int k = lo;
    while (i < mid && j < hi) {
        if (a[i] <= a[j])
            scratch[k++] = a[i++];
        else
            scratch[k++] = a[j++];
    }
    while (i < mid)
        scratch[k++] = a[i++];
    while (j < hi)
        scratch[k++] = a[j++];
    for (k = lo; k < hi; ++k)
        a[k] = scratch[k];
}

void merge_sort(int *a, int n)
{
    if (n < 2)
        return;
    int scratch[1024];
    for (int width = 1; width < n; width += width) {
        for (int lo = 0; lo < n; lo += width + width) {
            int mid = lo + width;
            if (mid > n)
                mid = n;
            int hi = lo + width + width;
            if (hi > n)
                hi = n;
            merge(a, scratch, lo, mid, hi);
        }
    }
}
