! EXPECT: prints 6
program t20
  implicit none
  integer :: r

  call outer(r)
  write(*, *) r

contains

  subroutine outer(x)
    integer, intent(out) :: x
    call helper(x)
  end subroutine outer

  subroutine helper(y)
    integer, intent(out) :: y
    y = 6
  end subroutine helper
end program t20