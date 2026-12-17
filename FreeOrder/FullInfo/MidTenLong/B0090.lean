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
def q90xInput : Cubes := ⟨⟨⟨0x0400150000000000,true⟩,⟨0x040015c000000000,true⟩⟩,⟨⟨0x04000023d70a3d70,true⟩,⟨0x0400003333333334,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04002627000000ab,true⟩⟩,⟨⟨0x0400005cba4f93fc,true⟩,⟨0x040000800000000e,true⟩⟩⟩
theorem q90xSmall : Oracle.Done pMidTen .long ⟨⟨23089744183296,23914377904128⟩,⟨153931627888,219902325556⟩,⟨1099511627776,41948945580203⟩,⟨398262768636,549755813902⟩⟩ 82 :=
  Oracle.stop ⟨⟨⟨23089744183296,23914377904128⟩,⟨153931627888,219902325556⟩,⟨1099511627776,41948945580203⟩,⟨399331831451,549755813902⟩⟩,⟨393,834⟩,⟨1099511609428,1099511618836⟩,⟨14699955067224,23760446276240⟩,⟨452,1717460⟩,⟨1099486948680,1099511617557⟩,⟨153931627888,8389789116072⟩,⟨393,31820⟩,⟨399331831451,549755813902⟩,⟨399331831451,549755813902⟩,⟨10466770640,549755813902⟩,⟨80686847034,295594124340024⟩,⟨399331831423,549755813874⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q90xDone : Solved pMidTen .long 82 1 q90xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q90xInput.get 0) (y:=⟨⟨23089744183296,23914377904128⟩,⟨153931627888,219902325556⟩,⟨1099511627776,41948945580203⟩,⟨398262768636,549755813902⟩⟩) (by decide +kernel)]
  exact q90xSmall
end FreeOrder.FullInfo.Packed.GenMidTenLong
