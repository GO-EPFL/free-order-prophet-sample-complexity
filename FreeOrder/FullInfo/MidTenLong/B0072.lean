import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.MidTenPanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.BatchLinks
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenMidTenLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q72xInput : Cubes := ⟨⟨⟨0x04000f0000000000,true⟩,⟨0x04000fc000000000,true⟩⟩,⟨⟨0x04000023d70a3d70,true⟩,⟨0x0400003333333334,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000e38124924cf,true⟩⟩,⟨⟨0x0400005cf84f2ef8,true⟩,⟨0x04000080000016c5,true⟩⟩⟩
theorem q72xSmall : Oracle.Done pMidTen .long ⟨⟨16492674416640,17317308137472⟩,⟨153931627888,219902325556⟩,⟨1099511627776,15633987740879⟩,⟨399302930168,549755819717⟩⟩ 81 :=
  Oracle.stop ⟨⟨⟨16492674416640,17317308137472⟩,⟨153931627888,219902325556⟩,⟨1099511627776,15633987740879⟩,⟨399330368005,549755819717⟩⟩,⟨158877,336344⟩,⟨1099506246272,1099508966587⟩,⟨13365876868452,17163376509584⟩,⟨182752,5778723⟩,⟨1099435601774,1099508592266⟩,⟨153931627888,3126797548188⟩,⟨158877,4782486⟩,⟨399330368005,549755819717⟩,⟨399330368005,549755819717⟩,⟨28084222030,549755819717⟩,⟨80686847034,5156622229442⟩,⟨399330356346,549755808058⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q72xDone : Solved pMidTen .long 81 1 q72xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q72xInput.get 0) (y:=⟨⟨16492674416640,17317308137472⟩,⟨153931627888,219902325556⟩,⟨1099511627776,15633987740879⟩,⟨399302930168,549755819717⟩⟩) (by decide +kernel)]
  exact q72xSmall
end FreeOrder.FullInfo.Packed.GenMidTenLong
