! EXPECT: ErrBounds
program e04
  implicit none
  integer :: a(3)

  a = [1, 2, 3]
  write(*, *) a(4)
end program e04
