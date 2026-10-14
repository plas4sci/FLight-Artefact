! EXPECT: ErrZeroStride
program e12
  implicit none
  integer :: i

  do i = 1, 5, 0
    write(*, *) i
  end do
end program e12
