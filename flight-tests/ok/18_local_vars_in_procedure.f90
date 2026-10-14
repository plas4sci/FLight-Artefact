! EXPECT: prints 12 (local t is separate from the caller's t)
program t18
  implicit none
  integer :: t, r

  t = 100
  r = f(3)
  write(*, *) r

contains

  integer function f(x)
    integer, intent(in) :: x
    integer :: t
    t = x * 4
    f = t
  end function f
end program t18
