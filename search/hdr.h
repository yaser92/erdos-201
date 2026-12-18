typedef unsigned long long uint64_t; typedef long long time_t;
int printf(const char*,...); int atoi(const char*); double atof(const char*); double log(double); double exp(double);
time_t _time64(time_t*); static time_t time(int x){return _time64((time_t*)0);} static double difftime(time_t a,time_t b){return (double)(a-b);}
int _flushall(void);
