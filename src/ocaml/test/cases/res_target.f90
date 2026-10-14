program res_target
    implicit none

contains
    function p(x)
        integer, intent(in) :: x
        integer, target :: p(3)
    end function p
end program res_target