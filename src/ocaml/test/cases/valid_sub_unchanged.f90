program valid_sub_unchanged
    implicit none

contains
    subroutine foo(a)
        integer, intent(in) :: a
        integer, parameter :: k = 1
        integer :: local
    end subroutine foo
end program valid_sub_unchanged