! EXPECT: prints 8
program t17
  implicit none
  integer :: r

  call setit(3, r)
  write(*, *) r

contains

  subroutine setit(a, res)
    integer, intent(in) :: a
    integer, intent(out) :: res
    res = a + 5
  end subroutine setit
end program t17
