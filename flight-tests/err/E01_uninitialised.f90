! EXPECT: ErrUninitialised
program e01
  implicit none
  integer :: x, y

  y = x
  write(*, *) y
end program e01
