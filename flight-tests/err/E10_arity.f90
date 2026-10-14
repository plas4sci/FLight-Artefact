! EXPECT: ErrArity (if no static check rejects it first)
program e10
  implicit none
  integer :: n

  n = 1
  call inc(n, n)

contains

  subroutine inc(x)
    integer, intent(inout) :: x
    x = x + 1
  end subroutine inc
end program e10
