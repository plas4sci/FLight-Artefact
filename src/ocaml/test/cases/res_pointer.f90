program res_pointer
    implicit none

contains
    function p(x)
        integer, intent(in) :: x
        integer, pointer :: p(:)
    end function p
end program res_pointer