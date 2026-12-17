import FreeOrder.FullInfo.AuxGrid.Page04
import FreeOrder.FullInfo.AuxGrid.Page06
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.PriceGrid.Page05
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q2xRead1 : Source := (Grid.page11264.discount.slice 256 1)
private theorem q2xRead1Ok : q2xRead1.Valid 1 Sample.v :=
  (Grid.verified11264.1.slice (i:=256) (m:=1) (by decide +kernel))
private def q2xRead2 : Source := (Grid.page11776.discount.slice 128 1)
private theorem q2xRead2Ok : q2xRead2.Valid 1 Sample.v :=
  (Grid.verified11776.1.slice (i:=128) (m:=1) (by decide +kernel))
private def q2xRead3 : Source := (Grid.page1024.discount.slice 301 1)
private theorem q2xRead3Ok : q2xRead3.Valid 1 Sample.v :=
  (Grid.verified1024.1.slice (i:=301) (m:=1) (by decide +kernel))
private def q2xRead4 : Source := (Grid.page1024.discount.slice 302 1)
private theorem q2xRead4Ok : q2xRead4.Valid 1 Sample.v :=
  (Grid.verified1024.1.slice (i:=302) (m:=1) (by decide +kernel))
private def q2xRead5 : Source := (Grid.page1024.discount.slice 224 1)
private theorem q2xRead5Ok : q2xRead5.Valid 1 Sample.v :=
  (Grid.verified1024.1.slice (i:=224) (m:=1) (by decide +kernel))
private def q2xRead6 : Source := (Grid.page1024.discount.slice 225 1)
private theorem q2xRead6Ok : q2xRead6.Valid 1 Sample.v :=
  (Grid.verified1024.1.slice (i:=225) (m:=1) (by decide +kernel))
private def q2xRead7 : Source := (Grid.page5120.discount.slice 104 1)
private theorem q2xRead7Ok : q2xRead7.Valid 1 Sample.v :=
  (Grid.verified5120.1.slice (i:=104) (m:=1) (by decide +kernel))
private def q2xRead8 : Source := (Grid.page6656.discount.slice 256 1)
private theorem q2xRead8Ok : q2xRead8.Valid 1 Sample.v :=
  (Grid.verified6656.1.slice (i:=256) (m:=1) (by decide +kernel))
private def q2xRead9 : Source := (Grid.aux4864.phi.slice 127 1)
private theorem q2xRead9Ok : q2xRead9.Valid 1 Sample.phi :=
  (Grid.certified4864.phi.slice (i:=127) (m:=1) (by decide +kernel))
private def q2xRead10 : Source := (Grid.aux4864.dphi.slice 127 1)
private theorem q2xRead10Ok : q2xRead10.Valid 1 Sample.dphi :=
  (Grid.certified4864.dphi.slice (i:=127) (m:=1) (by decide +kernel))
private def q2xRead11 : Source := (Grid.aux4864.dphi.slice 128 1)
private theorem q2xRead11Ok : q2xRead11.Valid 1 Sample.dphi :=
  (Grid.certified4864.dphi.slice (i:=128) (m:=1) (by decide +kernel))
private def q2xRead12 : Source := (Grid.aux6144.phi.slice 151 1)
private theorem q2xRead12Ok : q2xRead12.Valid 1 Sample.phi :=
  (Grid.certified6144.phi.slice (i:=151) (m:=1) (by decide +kernel))
private def q2xRead13 : Source := (Grid.aux6144.dphi.slice 151 1)
private theorem q2xRead13Ok : q2xRead13.Valid 1 Sample.dphi :=
  (Grid.certified6144.dphi.slice (i:=151) (m:=1) (by decide +kernel))
private def q2xRead14 : Source := (Grid.aux6144.dphi.slice 152 1)
private theorem q2xRead14Ok : q2xRead14.Valid 1 Sample.dphi :=
  (Grid.certified6144.dphi.slice (i:=152) (m:=1) (by decide +kernel))
private def q2xRead15 : Source := (Grid.aux4864.sinc.slice 127 1)
private theorem q2xRead15Ok : q2xRead15.Valid 1 Sample.sinc :=
  (Grid.certified4864.sinc.slice (i:=127) (m:=1) (by decide +kernel))
private def q2xRead16 : Source := (Grid.aux6144.sinc.slice 152 1)
private theorem q2xRead16Ok : q2xRead16.Valid 1 Sample.sinc :=
  (Grid.certified6144.sinc.slice (i:=152) (m:=1) (by decide +kernel))
private def q2xRead17 : Source := (Grid.aux4864.th.slice 127 1)
private theorem q2xRead17Ok : q2xRead17.Valid 1 Sample.th :=
  (Grid.certified4864.th.slice (i:=127) (m:=1) (by decide +kernel))
private def q2xRead18 : Source := (Grid.aux6144.th.slice 152 1)
private theorem q2xRead18Ok : q2xRead18.Valid 1 Sample.th :=
  (Grid.certified6144.th.slice (i:=152) (m:=1) (by decide +kernel))
def q2xInput : Cubes := ⟨⟨⟨0x040002d000000000,true⟩,⟨0x040002e800000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400008a3d70a3d6,true⟩⟩,⟨⟨0x04000289eaeaaaac,true⟩,⟨0x040002d8b3800002,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001002044433f,true⟩⟩⟩
def q2xContract : ContractData := ⟨⟨q2xRead1,q2xRead2⟩,⟨⟨0x04000052d0000000,true⟩,⟨q2xRead3,q2xRead4⟩⟩,⟨⟨0x0400004e00000000,true⟩,⟨q2xRead5,q2xRead6⟩⟩,⟨0x040001da12f684c1,0x0400021555555558⟩,⟨q2xRead7,q2xRead8⟩,⟨⟨q2xRead9,⟨q2xRead10,q2xRead11⟩⟩,⟨q2xRead12,⟨q2xRead13,q2xRead14⟩⟩⟩,⟨q2xRead15,q2xRead16⟩,⟨q2xRead17,q2xRead18⟩,⟨⟨0x04000109113ac815,0x04000115a9ca9091⟩,⟨0x040000d3a1ab0942,0x040001010bd0be50⟩,⟨0x04000059ef738d87,0x04000064d65f4e62⟩,⟨0x040000c041a4d06b,true⟩,⟨0x040001207bc8f68c,true⟩⟩⟩
theorem q2xContractValid : q2xContract.Valid 1 := ⟨⟨q2xRead1Ok,q2xRead2Ok⟩,⟨q2xRead3Ok,q2xRead4Ok⟩,⟨q2xRead5Ok,q2xRead6Ok⟩,⟨q2xRead7Ok,q2xRead8Ok⟩,⟨⟨q2xRead9Ok,⟨q2xRead10Ok,q2xRead11Ok⟩⟩,⟨q2xRead12Ok,⟨q2xRead13Ok,q2xRead14Ok⟩⟩⟩,⟨q2xRead15Ok,q2xRead16Ok⟩,⟨q2xRead17Ok,q2xRead18Ok⟩⟩
theorem q2xCheck : q2xContract.empty 1 .post q2xInput = true := by decide +kernel
theorem q2xDone  : Solved p13 .post 76 1 q2xInput := q2xContractValid.empty q2xCheck
end FreeOrder.FullInfo.Packed.GenPost13
