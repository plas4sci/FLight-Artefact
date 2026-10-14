! EXPECT: ErrBounds
program e04b
  implicit none
  integer :: a(3)

  a = [1, 2, 3]
  write(*, *) a(0)
end program e04b
