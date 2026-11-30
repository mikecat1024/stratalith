#include <stddef.h>
#include <stdint.h>
#include <sys/epoll.h>

int stratalith_epoll_open(void) {
    return epoll_create1(EPOLL_CLOEXEC);
}

int stratalith_epoll_watch(int poller, int fd, uint64_t token, int add, int read, int write) {
    if (!read && !write)
        return epoll_ctl(poller, EPOLL_CTL_DEL, fd, NULL);
    struct epoll_event event = {
        .events = (read ? EPOLLIN : 0) | (write ? EPOLLOUT : 0),
        .data.u64 = token,
    };
    return epoll_ctl(poller, add ? EPOLL_CTL_ADD : EPOLL_CTL_MOD, fd, &event);
}

int stratalith_epoll_wait(int poller, uint64_t *tokens, int capacity, int timeout_ms) {
    struct epoll_event events[64];
    int count = epoll_wait(poller, events, capacity < 64 ? capacity : 64, timeout_ms);
    for (int i = 0; i < count; ++i)
        tokens[i] = events[i].data.u64;
    return count;
}
