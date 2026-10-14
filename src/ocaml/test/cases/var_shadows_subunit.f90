program shadowing
    implicit none
    integer :: foo
    
contains
    subroutine foo (x)
        integer, intent(in) :: x
    end subroutine
end program