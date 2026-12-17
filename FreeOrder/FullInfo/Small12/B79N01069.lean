import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSmall12
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q125xRead1 : Source := ((Grid.page4608.discount.slice 0 1).append 1 (Grid.page6144.discount.slice 0 1))
private theorem q125xRead1Ok : q125xRead1.Valid 2 Sample.v :=
  ((Grid.verified4608.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified6144.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q125xRead2 : Source := ((Grid.page5120.discount.slice 256 1).append 1 (Grid.page6656.discount.slice 256 1))
private theorem q125xRead2Ok : q125xRead2.Valid 2 Sample.v :=
  ((Grid.verified5120.1.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified6656.1.slice (i:=256) (m:=1) (by decide +kernel)))
private def q125xRead3 : Source := ((Grid.page0.discount.slice 443 1).append 1 (Grid.page512.discount.slice 77 1))
private theorem q125xRead3Ok : q125xRead3.Valid 2 Sample.v :=
  ((Grid.verified0.1.slice (i:=443) (m:=1) (by decide +kernel)).append (Grid.verified512.1.slice (i:=77) (m:=1) (by decide +kernel)))
private def q125xRead4 : Source := ((Grid.page0.discount.slice 444 1).append 1 (Grid.page512.discount.slice 78 1))
private theorem q125xRead4Ok : q125xRead4.Valid 2 Sample.v :=
  ((Grid.verified0.1.slice (i:=444) (m:=1) (by decide +kernel)).append (Grid.verified512.1.slice (i:=78) (m:=1) (by decide +kernel)))
private def q125xRead5 : Source := (Grid.page1024.discount.pull 2 0x22a48)
private theorem q125xRead5Ok : q125xRead5.Valid 2 Sample.v :=
  (Grid.verified1024.1.pullFull 2 0x22a48)
private def q125xRead6 : Source := (Grid.page1024.discount.pull 2 0x22c49)
private theorem q125xRead6Ok : q125xRead6.Valid 2 Sample.v :=
  (Grid.verified1024.1.pullFull 2 0x22c49)
private def q125xRead7 : Source := ((Grid.page3584.discount.slice 425 1).append 1 (Grid.page5120.discount.slice 262 1))
private theorem q125xRead7Ok : q125xRead7.Valid 2 Sample.v :=
  ((Grid.verified3584.1.slice (i:=425) (m:=1) (by decide +kernel)).append (Grid.verified5120.1.slice (i:=262) (m:=1) (by decide +kernel)))
private def q125xRead8 : Source := ((Grid.page4608.discount.slice 325 1).append 1 (Grid.page6144.discount.slice 179 1))
private theorem q125xRead8Ok : q125xRead8.Valid 2 Sample.v :=
  ((Grid.verified4608.1.slice (i:=325) (m:=1) (by decide +kernel)).append (Grid.verified6144.1.slice (i:=179) (m:=1) (by decide +kernel)))
private def q125xRead9 : Source := ((Grid.aux256.phi.slice 187 1).append 1 (Grid.aux512.phi.slice 77 1))
private theorem q125xRead9Ok : q125xRead9.Valid 2 Sample.phi :=
  ((Grid.certified256.phi.slice (i:=187) (m:=1) (by decide +kernel)).append (Grid.certified512.phi.slice (i:=77) (m:=1) (by decide +kernel)))
private def q125xRead10 : Source := ((Grid.aux256.dphi.slice 187 1).append 1 (Grid.aux512.dphi.slice 77 1))
private theorem q125xRead10Ok : q125xRead10.Valid 2 Sample.dphi :=
  ((Grid.certified256.dphi.slice (i:=187) (m:=1) (by decide +kernel)).append (Grid.certified512.dphi.slice (i:=77) (m:=1) (by decide +kernel)))
private def q125xRead11 : Source := ((Grid.aux256.dphi.slice 188 1).append 1 (Grid.aux512.dphi.slice 78 1))
private theorem q125xRead11Ok : q125xRead11.Valid 2 Sample.dphi :=
  ((Grid.certified256.dphi.slice (i:=188) (m:=1) (by decide +kernel)).append (Grid.certified512.dphi.slice (i:=78) (m:=1) (by decide +kernel)))
private def q125xRead12 : Source := (Grid.aux512.phi.pull 2 0x1f256)
private theorem q125xRead12Ok : q125xRead12.Valid 2 Sample.phi :=
  (Grid.certified512.phi.short 2 0x1f256 (by decide +kernel))
private def q125xRead13 : Source := (Grid.aux512.dphi.pull 2 0x1f256)
private theorem q125xRead13Ok : q125xRead13.Valid 2 Sample.dphi :=
  (Grid.certified512.dphi.short 2 0x1f256 (by decide +kernel))
private def q125xRead14 : Source := (Grid.aux512.dphi.pull 2 0x1f457)
private theorem q125xRead14Ok : q125xRead14.Valid 2 Sample.dphi :=
  (Grid.certified512.dphi.short 2 0x1f457 (by decide +kernel))
private def q125xRead15 : Source := ((Grid.aux256.sinc.slice 187 1).append 1 (Grid.aux512.sinc.slice 77 1))
private theorem q125xRead15Ok : q125xRead15.Valid 2 Sample.sinc :=
  ((Grid.certified256.sinc.slice (i:=187) (m:=1) (by decide +kernel)).append (Grid.certified512.sinc.slice (i:=77) (m:=1) (by decide +kernel)))
private def q125xRead16 : Source := (Grid.aux512.sinc.pull 2 0x1f457)
private theorem q125xRead16Ok : q125xRead16.Valid 2 Sample.sinc :=
  (Grid.certified512.sinc.short 2 0x1f457 (by decide +kernel))
private def q125xRead17 : Source := ((Grid.aux256.th.slice 187 1).append 1 (Grid.aux512.th.slice 77 1))
private theorem q125xRead17Ok : q125xRead17.Valid 2 Sample.th :=
  ((Grid.certified256.th.slice (i:=187) (m:=1) (by decide +kernel)).append (Grid.certified512.th.slice (i:=77) (m:=1) (by decide +kernel)))
private def q125xRead18 : Source := (Grid.aux512.th.pull 2 0x1f457)
private theorem q125xRead18Ok : q125xRead18.Valid 2 Sample.th :=
  (Grid.certified512.th.short 2 0x1f457 (by decide +kernel))
def q125xInput : Cubes := ⟨⟨⟨0x040001800000000000000000000000000400012000000000,true⟩,⟨0x040001b00000000000000000000000000400015000000000,true⟩⟩,⟨⟨0x0400004ccccccccc00000000000000000400004ccccccccc,true⟩,⟨0x0400007ae147ae1500000000000000000400007ae147ae15,true⟩⟩,⟨⟨0x0400004cb1555554000000000000000004000039aeaaaaaa,true⟩,⟨0x040000631b2aaaa900000000000000000400004dea2aaaaa,true⟩⟩,⟨⟨0x0400006a1b997a9100000000000000000400004fb45b2d25,true⟩,⟨0x04000086f3a75a750000000000000000040000618076e8f9,true⟩⟩⟩
def q125xContract : ContractData := ⟨⟨q125xRead1,q125xRead2⟩,⟨⟨0x04000024d000000000000000000000000400001bb0000000,true⟩,⟨q125xRead3,q125xRead4⟩⟩,⟨⟨0x040000515000000000000000000000000400004480000000,true⟩,⟨q125xRead5,q125xRead6⟩⟩,⟨0x040002155555555300000000000000000400021555555553,0x040003555555555f0000000000000000040003555555555f⟩,⟨q125xRead7,q125xRead8⟩,⟨⟨q125xRead9,⟨q125xRead10,q125xRead11⟩⟩,⟨q125xRead12,⟨q125xRead13,q125xRead14⟩⟩⟩,⟨q125xRead15,q125xRead16⟩,⟨q125xRead17,q125xRead18⟩,⟨⟨0x0400010c3cafbc380000000000000000040001194c45ccac,0x04000113ebb5f3b500000000000000000400012a1419155f⟩,⟨0x040000e0f8472bd90000000000000000040000cbbd2b8f71,0x040001784be02f6d000000000000000004000158ffd3ce24⟩,⟨0x04000295455e4fc00000000000000000040003491ff4b4a9,0x0400035686f20a2e0000000000000000040004702792b63f⟩,⟨0x040000de5cc070620000000000000000040000e71e48e864,true⟩,⟨0x04000070888dc119000000000000000004000063d1131f05,true⟩⟩⟩
theorem q125xContractValid : q125xContract.Valid 2 := ⟨⟨q125xRead1Ok,q125xRead2Ok⟩,⟨q125xRead3Ok,q125xRead4Ok⟩,⟨q125xRead5Ok,q125xRead6Ok⟩,⟨q125xRead7Ok,q125xRead8Ok⟩,⟨⟨q125xRead9Ok,⟨q125xRead10Ok,q125xRead11Ok⟩⟩,⟨q125xRead12Ok,⟨q125xRead13Ok,q125xRead14Ok⟩⟩⟩,⟨q125xRead15Ok,q125xRead16Ok⟩,⟨q125xRead17Ok,q125xRead18Ok⟩⟩
theorem q125xCheck : q125xContract.empty 2 .small q125xInput = true := by decide +kernel
theorem q125xDone  : Solved p12 .small 79 2 q125xInput := q125xContractValid.empty q125xCheck
end FreeOrder.FullInfo.Packed.GenSmall12
