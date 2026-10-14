! EXPECT: ErrTypeMismatch (if no static check rejects it first)
program e09
  implicit none
  integer :: x

  x = .true.
end program e09
