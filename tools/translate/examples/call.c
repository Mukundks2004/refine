__attribute__((noinline))
unsigned double_value(unsigned value)
{
    return value * 2;
}

unsigned add_double(unsigned a, unsigned b)
{
    return double_value(a) + b;
}
