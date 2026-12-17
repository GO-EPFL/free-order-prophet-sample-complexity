import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q137xInput : Cubes := ⟨⟨⟨0x0400144000000000,true⟩,⟨0x040014a000000000,true⟩⟩,⟨⟨0x0400009999999999,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x04000b9a2000000e,true⟩,⟨0x040016344000001c,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001fd3bd1b2cb,true⟩⟩⟩
def q137xLeft : Cubes := ⟨⟨⟨0x0400144000000000,true⟩,⟨0x040014a000000000,true⟩⟩,⟨⟨0x0400009999999999,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x04000b9a2000000e,true⟩,⟨0x040010e730000015,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001c8c6af1920,true⟩⟩⟩
def q137xRight : Cubes := ⟨⟨⟨0x0400144000000000,true⟩,⟨0x040014a000000000,true⟩⟩,⟨⟨0x0400009999999999,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x040010e730000015,true⟩,⟨0x040016344000001c,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001c8c6af1920,true⟩⟩⟩
theorem q137xDone (hl : Solved p13 .post 80 1 q137xLeft) (hr : Solved p13 .post 80 1 q137xRight) :
    Solved p13 .post 81 1 q137xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q137xLeft.get 0) (y:=⟨⟨22265110462464,22677427322880⟩,⟨659706976665,791648371999⟩,⟨12756589740046,18585128796181⟩,⟨1099511627776,1961838450976⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q137xRight.get 0) (y:=⟨⟨22265110462464,22677427322880⟩,⟨659706976665,791648371999⟩,⟨18585128796181,24413667852316⟩,⟨1099511627776,1961838450976⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q137xInput.get 0) (y:=⟨⟨22265110462464,22677427322880⟩,⟨659706976665,791648371999⟩,⟨12756589740046,24413667852316⟩,⟨1099511627776,2187141952203⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨22265110462464,22677427322880⟩,⟨659706976665,791648371999⟩,⟨12756589740046,24413667852316⟩,⟨1099511627776,1961838450976⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13
