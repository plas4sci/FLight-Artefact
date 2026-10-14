program non_unique_args
implicit none

contains
    subroutine foo (x1, x1)
        integer :: x1
    end subroutine
end program