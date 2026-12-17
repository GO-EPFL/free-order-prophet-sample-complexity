import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.WidePanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.BatchLinks
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenWideLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q87xInput : Cubes := ⟨⟨⟨0x04000f0000000000,true⟩,⟨0x04000fc000000000,true⟩⟩,⟨⟨0x0400003333333333,true⟩,⟨0x040000570a3d70a4,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000a61b600000b,true⟩⟩,⟨⟨0x0400004f784ed3fc,true⟩,⟨0x0400008000002135,true⟩⟩⟩
theorem q87xSmall : Oracle.Done pWide .long ⟨⟨16492674416640,17317308137472⟩,⟨219902325555,373833953444⟩,⟨1099511627776,11414781558795⟩,⟨341320848380,549755822389⟩⟩ 80 :=
  Oracle.stop ⟨⟨⟨16492674416640,17317308137472⟩,⟨219902325555,373833953444⟩,⟨1099511627776,11414781558795⟩,⟨341403898167,549755822389⟩⟩,⟨158877,336344⟩,⟨1099506246272,1099508966587⟩,⟨12611648686648,17097405811917⟩,⟨194053,11474753⟩,⟨1099368534993,1099508416199⟩,⟨219902325555,3881025729992⟩,⟨158877,3491817⟩,⟨341403898167,549755822389⟩,⟨341403898167,549755822389⟩,⟨32885215881,549755822389⟩,⟨117662886796,9216068055403⟩,⟨341403881165,549755805387⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q87xDone : Solved pWide .long 80 1 q87xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q87xInput.get 0) (y:=⟨⟨16492674416640,17317308137472⟩,⟨219902325555,373833953444⟩,⟨1099511627776,11414781558795⟩,⟨341320848380,549755822389⟩⟩) (by decide +kernel)]
  exact q87xSmall
end FreeOrder.FullInfo.Packed.GenWideLong
