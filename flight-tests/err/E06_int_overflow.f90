! EXPECT: ErrIntOverflow, assuming 32-bit signed integers. Adjust the literal to
!         whatever bound the semantics uses.
program e06
  implicit none
  integer :: x

  x = 2147483647
  x = x + 1
  write(*, *) x
end program e06
