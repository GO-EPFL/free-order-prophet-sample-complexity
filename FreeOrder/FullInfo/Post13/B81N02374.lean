import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q129xInput : Cubes := ⟨⟨⟨0x0400138000000000,true⟩,⟨0x040013e000000000,true⟩⟩,⟨⟨0x0400009999999999,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x04000b362000000d,true⟩,⟨0x0400156c4000001b,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001fc6f1c0586,true⟩⟩⟩
def q129xLeft : Cubes := ⟨⟨⟨0x0400138000000000,true⟩,⟨0x040013e000000000,true⟩⟩,⟨⟨0x0400009999999999,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x04000b362000000d,true⟩,⟨0x0400105130000014,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001c84daa6edb,true⟩⟩⟩
def q129xRight : Cubes := ⟨⟨⟨0x0400138000000000,true⟩,⟨0x040013e000000000,true⟩⟩,⟨⟨0x0400009999999999,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400105130000014,true⟩,⟨0x0400156c4000001b,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001c84daa6edb,true⟩⟩⟩
theorem q129xDone (hl : Solved p13 .post 80 1 q129xLeft) (hr : Solved p13 .post 80 1 q129xRight) :
    Solved p13 .post 81 1 q129xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q129xLeft.get 0) (y:=⟨⟨21440476741632,21852793602048⟩,⟨659706976665,791648371999⟩,⟨12327093010445,17940883701780⟩,⟨1099511627776,1959808102107⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q129xRight.get 0) (y:=⟨⟨21440476741632,21852793602048⟩,⟨659706976665,791648371999⟩,⟨17940883701780,23554674393115⟩,⟨1099511627776,1959808102107⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q129xInput.get 0) (y:=⟨⟨21440476741632,21852793602048⟩,⟨659706976665,791648371999⟩,⟨12327093010445,23554674393115⟩,⟨1099511627776,2183707493766⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨21440476741632,21852793602048⟩,⟨659706976665,791648371999⟩,⟨12327093010445,23554674393115⟩,⟨1099511627776,1959808102107⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13
