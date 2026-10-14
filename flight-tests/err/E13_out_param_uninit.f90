! EXPECT: ErrUninitialised (intent(out) param is never set, then read by caller)
program e13
  implicit none
  integer :: r

  call noop(r)
  write(*, *) r

contains

  subroutine noop(x)
    integer, intent(out) :: x
  end subroutine noop
end program e13
