! EXPECT: ErrStrayControl (cycle outside any loop)
program e11b
  implicit none
  integer :: x

  x = 1
  cycle
  x = 2
end program e11b
