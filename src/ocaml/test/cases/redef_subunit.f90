program redef
implicit none

contains
    subroutine foo (x)
        integer, intent(in) :: x
    end subroutine

    subroutine foo (x)
        integer, intent(in) :: x
    end subroutine
end program