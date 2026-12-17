import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q171xInput : Cubes := ⟨⟨⟨0x040017a000000000,true⟩,⟨0x0400180000000000,true⟩⟩,⟨⟨0x0400009999999999,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x04000d2a20000010,true⟩,⟨0x0400195440000020,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001ff9ef5a72e,true⟩⟩⟩
def q171xLeft : Cubes := ⟨⟨⟨0x040017a000000000,true⟩,⟨0x0400180000000000,true⟩⟩,⟨⟨0x0400009999999999,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x04000d2a20000010,true⟩,⟨0x0400133f30000018,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001ca42645804,true⟩⟩⟩
def q171xRight : Cubes := ⟨⟨⟨0x040017a000000000,true⟩,⟨0x0400180000000000,true⟩⟩,⟨⟨0x0400009999999999,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400133f30000018,true⟩,⟨0x0400195440000020,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001ca42645804,true⟩⟩⟩
theorem q171xDone (hl : Solved p13 .post 80 1 q171xLeft) (hr : Solved p13 .post 80 1 q171xRight) :
    Solved p13 .post 81 1 q171xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q171xLeft.get 0) (y:=⟨⟨25975962206208,26388279066624⟩,⟨659706976665,791648371999⟩,⟨14474576658448,21162109173784⟩,⟨1099511627776,1968208893956⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q171xRight.get 0) (y:=⟨⟨25975962206208,26388279066624⟩,⟨659706976665,791648371999⟩,⟨21162109173784,27849641689120⟩,⟨1099511627776,1968208893956⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q171xInput.get 0) (y:=⟨⟨25975962206208,26388279066624⟩,⟨659706976665,791648371999⟩,⟨14474576658448,27849641689120⟩,⟨1099511627776,2197395187502⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨25975962206208,26388279066624⟩,⟨659706976665,791648371999⟩,⟨14474576658448,27849641689120⟩,⟨1099511627776,1968208893956⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13
