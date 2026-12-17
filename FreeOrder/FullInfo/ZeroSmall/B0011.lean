import FreeOrder.FullInfo.MixedChecks
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page04
import FreeOrder.FullInfo.PriceGrid.Page06
import FreeOrder.FullInfo.MiddleZero
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenZeroSmall
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q11xRead1 : Source := (Grid.page12800.discount.slice 256 1)
private theorem q11xRead1Ok : q11xRead1.Valid 1 Sample.v :=
  (Grid.verified12800.1.slice (i:=256) (m:=1) (by decide +kernel))
private def q11xRead2 : Source := (Grid.page13824.discount.slice 0 1)
private theorem q11xRead2Ok : q11xRead2.Valid 1 Sample.v :=
  (Grid.verified13824.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q11xRead3 : Source := (Grid.page0.discount.slice 0 1)
private theorem q11xRead3Ok : q11xRead3.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q11xRead4 : Source := (Grid.page0.discount.slice 1 1)
private theorem q11xRead4Ok : q11xRead4.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=1) (m:=1) (by decide +kernel))
private def q11xRead5 : Source := (Grid.page9728.discount.slice 237 1)
private theorem q11xRead5Ok : q11xRead5.Valid 1 Sample.v :=
  (Grid.verified9728.1.slice (i:=237) (m:=1) (by decide +kernel))
private def q11xRead6 : Source := (Grid.page9728.discount.slice 238 1)
private theorem q11xRead6Ok : q11xRead6.Valid 1 Sample.v :=
  (Grid.verified9728.1.slice (i:=238) (m:=1) (by decide +kernel))
private def q11xRead7 : Source := (Grid.page12800.discount.slice 249 1)
private theorem q11xRead7Ok : q11xRead7.Valid 1 Sample.v :=
  (Grid.verified12800.1.slice (i:=249) (m:=1) (by decide +kernel))
private def q11xRead8 : Source := (Grid.aux0.phi.slice 0 1)
private theorem q11xRead8Ok : q11xRead8.Valid 1 Sample.phi :=
  (Grid.certified0.phi.slice (i:=0) (m:=1) (by decide +kernel))
private def q11xRead9 : Source := (Grid.aux0.dphi.slice 0 1)
private theorem q11xRead9Ok : q11xRead9.Valid 1 Sample.dphi :=
  (Grid.certified0.dphi.slice (i:=0) (m:=1) (by decide +kernel))
private def q11xRead10 : Source := (Grid.aux0.dphi.slice 1 1)
private theorem q11xRead10Ok : q11xRead10.Valid 1 Sample.dphi :=
  (Grid.certified0.dphi.slice (i:=1) (m:=1) (by decide +kernel))
private def q11xRead11 : Source := (Grid.aux0.phi.slice 6 1)
private theorem q11xRead11Ok : q11xRead11.Valid 1 Sample.phi :=
  (Grid.certified0.phi.slice (i:=6) (m:=1) (by decide +kernel))
private def q11xRead12 : Source := (Grid.aux0.dphi.slice 6 1)
private theorem q11xRead12Ok : q11xRead12.Valid 1 Sample.dphi :=
  (Grid.certified0.dphi.slice (i:=6) (m:=1) (by decide +kernel))
private def q11xRead13 : Source := (Grid.aux0.dphi.slice 7 1)
private theorem q11xRead13Ok : q11xRead13.Valid 1 Sample.dphi :=
  (Grid.certified0.dphi.slice (i:=7) (m:=1) (by decide +kernel))
private def q11xRead14 : Source := (Grid.aux0.sinc.slice 0 1)
private theorem q11xRead14Ok : q11xRead14.Valid 1 Sample.sinc :=
  (Grid.certified0.sinc.slice (i:=0) (m:=1) (by decide +kernel))
private def q11xRead15 : Source := (Grid.aux0.sinc.slice 7 1)
private theorem q11xRead15Ok : q11xRead15.Valid 1 Sample.sinc :=
  (Grid.certified0.sinc.slice (i:=7) (m:=1) (by decide +kernel))
private def q11xRead16 : Source := (Grid.aux0.th.slice 0 1)
private theorem q11xRead16Ok : q11xRead16.Valid 1 Sample.th :=
  (Grid.certified0.th.slice (i:=0) (m:=1) (by decide +kernel))
private def q11xRead17 : Source := (Grid.aux0.th.slice 7 1)
private theorem q11xRead17Ok : q11xRead17.Valid 1 Sample.th :=
  (Grid.certified0.th.slice (i:=7) (m:=1) (by decide +kernel))
private def q11xRead18 : Source := (Grid.page13312.discount.slice 128 1)
private theorem q11xRead18Ok : q11xRead18.Valid 1 Sample.v :=
  (Grid.verified13312.1.slice (i:=128) (m:=1) (by decide +kernel))
private def q11xRead19 : Source := (Grid.aux0.phi.slice 2 1)
private theorem q11xRead19Ok : q11xRead19.Valid 1 Sample.phi :=
  (Grid.certified0.phi.slice (i:=2) (m:=1) (by decide +kernel))
private def q11xRead20 : Source := (Grid.aux0.dphi.slice 2 1)
private theorem q11xRead20Ok : q11xRead20.Valid 1 Sample.dphi :=
  (Grid.certified0.dphi.slice (i:=2) (m:=1) (by decide +kernel))
private def q11xRead21 : Source := (Grid.aux0.dphi.slice 3 1)
private theorem q11xRead21Ok : q11xRead21.Valid 1 Sample.dphi :=
  (Grid.certified0.dphi.slice (i:=3) (m:=1) (by decide +kernel))
private def q11xRead22 : Source := (Grid.page12800.price.slice 256 1)
private theorem q11xRead22Ok : q11xRead22.Valid 1 Sample.U :=
  (Grid.verified12800.2.slice (i:=256) (m:=1) (by decide +kernel))
private def q11xRead23 : Source := (Grid.page13824.price.slice 1 1)
private theorem q11xRead23Ok : q11xRead23.Valid 1 Sample.U :=
  (Grid.verified13824.2.slice (i:=1) (m:=1) (by decide +kernel))
private def q11xRead24 : Source := (Grid.page13312.price.slice 128 1)
private theorem q11xRead24Ok : q11xRead24.Valid 1 Sample.U :=
  (Grid.verified13312.2.slice (i:=128) (m:=1) (by decide +kernel))
private def q11xRead25 : Source := (Grid.page13312.price.slice 129 1)
private theorem q11xRead25Ok : q11xRead25.Valid 1 Sample.U :=
  (Grid.verified13312.2.slice (i:=129) (m:=1) (by decide +kernel))
private def q11xRead26 : Source := (Grid.page0.discount.slice 5 1)
private theorem q11xRead26Ok : q11xRead26.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=5) (m:=1) (by decide +kernel))
private def q11xRead27 : Source := (Grid.aux0.psi.slice 2 1)
private theorem q11xRead27Ok : q11xRead27.Valid 1 Sample.psi :=
  (Grid.certified0.psi.slice (i:=2) (m:=1) (by decide +kernel))
private def q11xRead28 : Source := (Grid.aux0.psi.slice 3 1)
private theorem q11xRead28Ok : q11xRead28.Valid 1 Sample.psi :=
  (Grid.certified0.psi.slice (i:=3) (m:=1) (by decide +kernel))
private def q11xRead29 : Source := (Grid.aux0.psi.slice 0 1)
private theorem q11xRead29Ok : q11xRead29.Valid 1 Sample.psi :=
  (Grid.certified0.psi.slice (i:=0) (m:=1) (by decide +kernel))
private def q11xRead30 : Source := (Grid.aux0.psi.slice 7 1)
private theorem q11xRead30Ok : q11xRead30.Valid 1 Sample.psi :=
  (Grid.certified0.psi.slice (i:=7) (m:=1) (by decide +kernel))
private def q11xRead31 : Source := (Grid.page0.discount.slice 6 1)
private theorem q11xRead31Ok : q11xRead31.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=6) (m:=1) (by decide +kernel))
private def q11xRead32 : Source := (Grid.page0.discount.slice 11 1)
private theorem q11xRead32Ok : q11xRead32.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=11) (m:=1) (by decide +kernel))
def q11xInput : Cubes := ⟨⟨⟨0x0400033000000000,true⟩,⟨0x0400036000000000,true⟩⟩,⟨⟨0x0400000083126e97,true⟩,⟨0x0400000189374bc7,true⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨0x0400004000000000,true⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨0x0400008000000000,true⟩⟩⟩
def q11xLeaf : LeafData := ⟨⟨⟨q11xRead1,q11xRead2⟩,⟨⟨0x0400000000000000,true⟩,⟨q11xRead3,q11xRead4⟩⟩,⟨⟨0x0400026ed0000000,true⟩,⟨q11xRead5,q11xRead6⟩⟩,⟨0x0400a6aaaaaa8557,0x0401f40000021b11⟩,⟨q11xRead7,q11xRead2⟩,⟨⟨q11xRead8,⟨q11xRead9,q11xRead10⟩⟩,⟨q11xRead11,⟨q11xRead12,q11xRead13⟩⟩⟩,⟨q11xRead14,q11xRead15⟩,⟨q11xRead16,q11xRead17⟩,⟨⟨0x040001004cd3209d,0x04000100702cf1c4⟩,⟨0x04005007faefd090,0x0400f1bf0306d6fa⟩,⟨0x0400010000000000,0x0400010000000000⟩,⟨0x040000fff6705c57,true⟩,⟨0x0400005a827999fc,true⟩⟩⟩,⟨⟨q11xRead18,(some ⟨⟨q11xRead19,⟨q11xRead20,q11xRead21⟩⟩,⟨q11xRead9,q11xRead13⟩,⟨⟨q11xRead8,⟨q11xRead9,q11xRead10⟩⟩,⟨q11xRead11,⟨q11xRead12,q11xRead13⟩⟩⟩⟩)⟩,⟨⟨q11xRead22,q11xRead23⟩,⟨q11xRead24,q11xRead25⟩,q11xRead26,q11xRead3,⟨0x0400010911f8d9d2,0x0400010b0572f23c⟩,⟨0x040001f1bcaa551d,0x040001f1bcb70455⟩,⟨0x040002092dff6a2c,0x040002092e0d5279⟩⟩,⟨⟨0x0400000000000000,0x0400000000000000,0x0400000000000000,0x0400000000000000⟩,⟨0x040000ff9dd7de41,0x0400010000000000,0x040000ffdf3f958f,0x040000ffdf3f9590⟩,⟨0x040000cd2f91b4a2,0x040000d464cad7e0,0x040000d0e57e47bd,0x040000d0e57e47be⟩,⟨0x0400000000000000,0x0400000000000000,0x0400000000000000,0x0400000000000000⟩,⟨0x040000fd62a88557,0x0400010000000000,0x040000fecd92e95a,0x040000fecd92e95b⟩⟩,⟨0x040001f1bcaa551d,0x040002092e0d5279,0x040001fd921571e8,0x040001fd921571e9⟩,⟨0x0400000000000000,0x0400000000000000,0x0400000000000000,0x0400000000000000⟩,⟨⟨0x0400000000000000,0x0400000000000000,0x0400000000000000,0x0400000000000000⟩,⟨0x0400000000000000,0x0400000000000000,0x0400000000000000,0x0400000000000000⟩,0x0400000000000000,0x0400000000000000⟩⟩,(some ⟨⟨⟨q11xRead27,q11xRead28⟩,⟨q11xRead9,q11xRead13⟩,⟨⟨q11xRead8,⟨q11xRead9,q11xRead10⟩⟩,⟨q11xRead11,⟨q11xRead12,q11xRead13⟩⟩⟩,⟨q11xRead29,q11xRead30⟩,⟨0x040000ffcedc18c5,0x0400010000000000⟩⟩,⟨0x040001f08f6c7f69,0x0400020b371713b4,0x040001fd8a140b6a,0x040001fd8a140b6b⟩⟩)⟩
theorem q11xLeafValid : q11xLeaf.Valid 1 := ⟨⟨⟨q11xRead1Ok,q11xRead2Ok⟩,⟨q11xRead3Ok,q11xRead4Ok⟩,⟨q11xRead5Ok,q11xRead6Ok⟩,⟨q11xRead7Ok,q11xRead2Ok⟩,⟨⟨q11xRead8Ok,⟨q11xRead9Ok,q11xRead10Ok⟩⟩,⟨q11xRead11Ok,⟨q11xRead12Ok,q11xRead13Ok⟩⟩⟩,⟨q11xRead14Ok,q11xRead15Ok⟩,⟨q11xRead16Ok,q11xRead17Ok⟩⟩,⟨⟨q11xRead18Ok,(by intro t ht; cases ht; exact ⟨⟨q11xRead19Ok,⟨q11xRead20Ok,q11xRead21Ok⟩⟩,⟨q11xRead9Ok,q11xRead13Ok⟩,⟨⟨q11xRead8Ok,⟨q11xRead9Ok,q11xRead10Ok⟩⟩,⟨q11xRead11Ok,⟨q11xRead12Ok,q11xRead13Ok⟩⟩⟩⟩)⟩,⟨⟨q11xRead22Ok,q11xRead23Ok⟩,⟨q11xRead24Ok,q11xRead25Ok⟩,q11xRead26Ok,q11xRead3Ok⟩⟩,(by intro t ht; cases ht; exact ⟨⟨q11xRead27Ok,q11xRead28Ok⟩,⟨q11xRead9Ok,q11xRead13Ok⟩,⟨⟨q11xRead8Ok,⟨q11xRead9Ok,q11xRead10Ok⟩⟩,⟨q11xRead11Ok,⟨q11xRead12Ok,q11xRead13Ok⟩⟩⟩,⟨q11xRead29Ok,q11xRead30Ok⟩⟩)⟩
def q11xPay : BasicRead := ⟨⟨q11xRead3,q11xRead31⟩,⟨q11xRead3,q11xRead32⟩,(.left ⟨0x0400004e8a10d83e,0x04000053d0f526b5⟩ ⟨⟨0x040000c235116c84,0x040000d27113ac9d⟩,⟨0x040000f7dd52fbb8,0x040000ff065c83e2⟩⟩ ⟨⟨0x040000c29a1f9a72,0x040000d716a4a94d⟩,⟨0x040000f713aae2cf,0x040000ff0374f2bc⟩⟩ ⟨⟨0x040000ec839d1a0c,0x04000115c657a037⟩,⟨0x040000eb6361e4f6,0x040000fdaf4ec8b3⟩⟩),⟨0x04029b2aa07b4663,0x04029b2aa07b4664⟩,⟨0x0400183a4fdcf5fb,0x0400183a4fdcf5fc⟩⟩
theorem q11xPayValid : q11xPay.Valid 1 := ⟨⟨q11xRead3Ok,q11xRead31Ok⟩,⟨q11xRead3Ok,q11xRead32Ok⟩⟩
theorem q11xCheck : Mixed.Tiny.basic q11xLeaf 1 pMiddleZero .small q11xInput q11xPay = true := by decide +kernel
theorem q11xDone  : Solved pMiddleZero .small 1 1 q11xInput := Mixed.Tiny.basic_sound q11xLeafValid q11xPayValid q11xCheck
end FreeOrder.FullInfo.Packed.GenZeroSmall
