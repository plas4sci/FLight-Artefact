! EXPECT: ErrStrayControl (exit outside any loop)
program e11
  implicit none
  integer :: x

  x = 1
  exit
  x = 2
end program e11
