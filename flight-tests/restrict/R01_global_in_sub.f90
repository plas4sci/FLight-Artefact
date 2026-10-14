! EXPECT: FlightRestriction GlobalVar "g"
program r01
  implicit none
  integer :: g

  g = 1
  call s()

contains

  subroutine s()
    g = 2
  end subroutine s
end program r01
