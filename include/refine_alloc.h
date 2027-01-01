#ifndef REFINE_ALLOC_H
#define REFINE_ALLOC_H

typedef __SIZE_TYPE__ size_t;

extern void *malloc(size_t bytes);
extern void free(void *address);

#endif
