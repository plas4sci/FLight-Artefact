! EXPECT: prints 3 (n incremented twice)
program t16
  implicit none
  integer :: n

  n = 1
  call inc(n)
  call inc(n)
  write(*, *) n

contains

  subroutine inc(x)
    integer, intent(inout) :: x
    x = x + 1
  end subroutine inc
end program t16
