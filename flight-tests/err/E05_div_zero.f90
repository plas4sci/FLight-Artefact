! EXPECT: ErrDivZero
program e05
  implicit none
  integer :: x, z

  z = 0
  x = 10 / z
  write(*, *) x
end program e05
