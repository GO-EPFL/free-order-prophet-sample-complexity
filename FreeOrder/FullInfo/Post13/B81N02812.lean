import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q169xInput : Cubes := ⟨⟨⟨0x0400174000000000,true⟩,⟨0x040017a000000000,true⟩⟩,⟨⟨0x0400009999999999,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x04000d2a20000010,true⟩,⟨0x0400195440000020,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001ff9ef5a634,true⟩⟩⟩
def q169xLeft : Cubes := ⟨⟨⟨0x0400174000000000,true⟩,⟨0x040017a000000000,true⟩⟩,⟨⟨0x0400009999999999,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x04000d2a20000010,true⟩,⟨0x0400133f30000018,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001ca4264570a,true⟩⟩⟩
def q169xRight : Cubes := ⟨⟨⟨0x0400174000000000,true⟩,⟨0x040017a000000000,true⟩⟩,⟨⟨0x0400009999999999,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400133f30000018,true⟩,⟨0x0400195440000020,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001ca4264570a,true⟩⟩⟩
theorem q169xDone (hl : Solved p13 .post 80 1 q169xLeft) (hr : Solved p13 .post 80 1 q169xRight) :
    Solved p13 .post 81 1 q169xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q169xLeft.get 0) (y:=⟨⟨25563645345792,25975962206208⟩,⟨659706976665,791648371999⟩,⟨14474576658448,21162109173784⟩,⟨1099511627776,1968208893706⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q169xRight.get 0) (y:=⟨⟨25563645345792,25975962206208⟩,⟨659706976665,791648371999⟩,⟨21162109173784,27849641689120⟩,⟨1099511627776,1968208893706⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q169xInput.get 0) (y:=⟨⟨25563645345792,25975962206208⟩,⟨659706976665,791648371999⟩,⟨14474576658448,27849641689120⟩,⟨1099511627776,2197395187252⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨25563645345792,25975962206208⟩,⟨659706976665,791648371999⟩,⟨14474576658448,27849641689120⟩,⟨1099511627776,1968208893706⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13
