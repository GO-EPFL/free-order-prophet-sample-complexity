import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.PriceGrid.Page04
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSmall12
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q99xRead1 : Source := (((Grid.page4608.discount.slice 384 1).append 1 (Grid.page5632.discount.slice 128 1)).append 2 (Grid.page7680.discount.slice 0 1))
private theorem q99xRead1Ok : q99xRead1.Valid 3 Sample.v :=
  (((Grid.verified4608.1.slice (i:=384) (m:=1) (by decide +kernel)).append (Grid.verified5632.1.slice (i:=128) (m:=1) (by decide +kernel))).append (Grid.verified7680.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q99xRead2 : Source := (((Grid.page5120.discount.slice 256 1).append 1 (Grid.page6144.discount.slice 0 1)).append 2 (Grid.page8192.discount.slice 256 1))
private theorem q99xRead2Ok : q99xRead2.Valid 3 Sample.v :=
  (((Grid.verified5120.1.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified6144.1.slice (i:=0) (m:=1) (by decide +kernel))).append (Grid.verified8192.1.slice (i:=256) (m:=1) (by decide +kernel)))
private def q99xRead3 : Source := ((Grid.page0.discount.slice 489 1).append 1 (Grid.page512.discount.pull 2 0x34c31))
private theorem q99xRead3Ok : q99xRead3.Valid 3 Sample.v :=
  ((Grid.verified0.1.slice (i:=489) (m:=1) (by decide +kernel)).append (Grid.verified512.1.pullFull 2 0x34c31))
private def q99xRead4 : Source := ((Grid.page0.discount.slice 490 1).append 1 (Grid.page512.discount.pull 2 0x34e32))
private theorem q99xRead4Ok : q99xRead4.Valid 3 Sample.v :=
  ((Grid.verified0.1.slice (i:=490) (m:=1) (by decide +kernel)).append (Grid.verified512.1.pullFull 2 0x34e32))
private def q99xRead5 : Source := (Grid.page1024.discount.pull 3 0x5f5da88)
private theorem q99xRead5Ok : q99xRead5.Valid 3 Sample.v :=
  (Grid.verified1024.1.pullFull 3 0x5f5da88)
private def q99xRead6 : Source := (Grid.page1024.discount.pull 3 0x5f9dc89)
private theorem q99xRead6Ok : q99xRead6.Valid 3 Sample.v :=
  (Grid.verified1024.1.pullFull 3 0x5f9dc89)
private def q99xRead7 : Source := (((Grid.page4096.discount.slice 142 1).append 1 (Grid.page4608.discount.slice 242 1)).append 2 (Grid.page6144.discount.slice 221 1))
private theorem q99xRead7Ok : q99xRead7.Valid 3 Sample.v :=
  (((Grid.verified4096.1.slice (i:=142) (m:=1) (by decide +kernel)).append (Grid.verified4608.1.slice (i:=242) (m:=1) (by decide +kernel))).append (Grid.verified6144.1.slice (i:=221) (m:=1) (by decide +kernel)))
private def q99xRead8 : Source := (((Grid.page4608.discount.slice 279 1).append 1 (Grid.page5120.discount.slice 463 1)).append 2 (Grid.page7168.discount.slice 346 1))
private theorem q99xRead8Ok : q99xRead8.Valid 3 Sample.v :=
  (((Grid.verified4608.1.slice (i:=279) (m:=1) (by decide +kernel)).append (Grid.verified5120.1.slice (i:=463) (m:=1) (by decide +kernel))).append (Grid.verified7168.1.slice (i:=346) (m:=1) (by decide +kernel)))
private def q99xRead9 : Source := (((Grid.aux256.phi.slice 233 1).append 1 (Grid.aux512.phi.slice 49 1)).append 2 (Grid.aux768.phi.slice 166 1))
private theorem q99xRead9Ok : q99xRead9.Valid 3 Sample.phi :=
  (((Grid.certified256.phi.slice (i:=233) (m:=1) (by decide +kernel)).append (Grid.certified512.phi.slice (i:=49) (m:=1) (by decide +kernel))).append (Grid.certified768.phi.slice (i:=166) (m:=1) (by decide +kernel)))
private def q99xRead10 : Source := (((Grid.aux256.dphi.slice 233 1).append 1 (Grid.aux512.dphi.slice 49 1)).append 2 (Grid.aux768.dphi.slice 166 1))
private theorem q99xRead10Ok : q99xRead10.Valid 3 Sample.dphi :=
  (((Grid.certified256.dphi.slice (i:=233) (m:=1) (by decide +kernel)).append (Grid.certified512.dphi.slice (i:=49) (m:=1) (by decide +kernel))).append (Grid.certified768.dphi.slice (i:=166) (m:=1) (by decide +kernel)))
private def q99xRead11 : Source := (((Grid.aux256.dphi.slice 234 1).append 1 (Grid.aux512.dphi.slice 50 1)).append 2 (Grid.aux768.dphi.slice 167 1))
private theorem q99xRead11Ok : q99xRead11.Valid 3 Sample.dphi :=
  (((Grid.certified256.dphi.slice (i:=234) (m:=1) (by decide +kernel)).append (Grid.certified512.dphi.slice (i:=50) (m:=1) (by decide +kernel))).append (Grid.certified768.dphi.slice (i:=167) (m:=1) (by decide +kernel)))
private def q99xRead12 : Source := (((Grid.aux512.phi.slice 241 1).append 1 (Grid.aux768.phi.slice 141 1)).append 2 (Grid.aux1280.phi.slice 34 1))
private theorem q99xRead12Ok : q99xRead12.Valid 3 Sample.phi :=
  (((Grid.certified512.phi.slice (i:=241) (m:=1) (by decide +kernel)).append (Grid.certified768.phi.slice (i:=141) (m:=1) (by decide +kernel))).append (Grid.certified1280.phi.slice (i:=34) (m:=1) (by decide +kernel)))
private def q99xRead13 : Source := (((Grid.aux512.dphi.slice 241 1).append 1 (Grid.aux768.dphi.slice 141 1)).append 2 (Grid.aux1280.dphi.slice 34 1))
private theorem q99xRead13Ok : q99xRead13.Valid 3 Sample.dphi :=
  (((Grid.certified512.dphi.slice (i:=241) (m:=1) (by decide +kernel)).append (Grid.certified768.dphi.slice (i:=141) (m:=1) (by decide +kernel))).append (Grid.certified1280.dphi.slice (i:=34) (m:=1) (by decide +kernel)))
private def q99xRead14 : Source := (((Grid.aux512.dphi.slice 242 1).append 1 (Grid.aux768.dphi.slice 142 1)).append 2 (Grid.aux1280.dphi.slice 35 1))
private theorem q99xRead14Ok : q99xRead14.Valid 3 Sample.dphi :=
  (((Grid.certified512.dphi.slice (i:=242) (m:=1) (by decide +kernel)).append (Grid.certified768.dphi.slice (i:=142) (m:=1) (by decide +kernel))).append (Grid.certified1280.dphi.slice (i:=35) (m:=1) (by decide +kernel)))
private def q99xRead15 : Source := (((Grid.aux256.sinc.slice 233 1).append 1 (Grid.aux512.sinc.slice 49 1)).append 2 (Grid.aux768.sinc.slice 166 1))
private theorem q99xRead15Ok : q99xRead15.Valid 3 Sample.sinc :=
  (((Grid.certified256.sinc.slice (i:=233) (m:=1) (by decide +kernel)).append (Grid.certified512.sinc.slice (i:=49) (m:=1) (by decide +kernel))).append (Grid.certified768.sinc.slice (i:=166) (m:=1) (by decide +kernel)))
private def q99xRead16 : Source := (((Grid.aux512.sinc.slice 242 1).append 1 (Grid.aux768.sinc.slice 142 1)).append 2 (Grid.aux1280.sinc.slice 35 1))
private theorem q99xRead16Ok : q99xRead16.Valid 3 Sample.sinc :=
  (((Grid.certified512.sinc.slice (i:=242) (m:=1) (by decide +kernel)).append (Grid.certified768.sinc.slice (i:=142) (m:=1) (by decide +kernel))).append (Grid.certified1280.sinc.slice (i:=35) (m:=1) (by decide +kernel)))
private def q99xRead17 : Source := (((Grid.aux256.th.slice 233 1).append 1 (Grid.aux512.th.slice 49 1)).append 2 (Grid.aux768.th.slice 166 1))
private theorem q99xRead17Ok : q99xRead17.Valid 3 Sample.th :=
  (((Grid.certified256.th.slice (i:=233) (m:=1) (by decide +kernel)).append (Grid.certified512.th.slice (i:=49) (m:=1) (by decide +kernel))).append (Grid.certified768.th.slice (i:=166) (m:=1) (by decide +kernel)))
private def q99xRead18 : Source := (((Grid.aux512.th.slice 242 1).append 1 (Grid.aux768.th.slice 142 1)).append 2 (Grid.aux1280.th.slice 35 1))
private theorem q99xRead18Ok : q99xRead18.Valid 3 Sample.th :=
  (((Grid.certified512.th.slice (i:=242) (m:=1) (by decide +kernel)).append (Grid.certified768.th.slice (i:=142) (m:=1) (by decide +kernel))).append (Grid.certified1280.th.slice (i:=35) (m:=1) (by decide +kernel)))
def q99xInput : Cubes := ⟨⟨⟨0x040001e0000000000000000000000000040001680000000000000000000000000400013800000000,true⟩,⟨0x04000210000000000000000000000000040001800000000000000000000000000400015000000000,true⟩⟩,⟨⟨0x04000063d70a3d7000000000000000000400004ccccccccc00000000000000000400004ccccccccc,true⟩,⟨0x0400007ae147ae1500000000000000000400007ae147ae1500000000000000000400007ae147ae15,true⟩⟩,⟨⟨0x04000080a5ffffff00000000000000000400006225aaaaaa00000000000000000400004dea2aaaaa,true⟩,⟨0x040000ab19555555000000000000000004000076612aaaaa00000000000000000400006225aaaaaa,true⟩⟩,⟨⟨0x0400005cb60d514e000000000000000004000058b6b1baf60000000000000000040000508045a3fb,true⟩,⟨0x04000079a6cbe8be0000000000000000040000618076e8f90000000000000000040000618076e8f9,true⟩⟩⟩
def q99xContract : ContractData := ⟨⟨q99xRead1,q99xRead2⟩,⟨⟨0x0400003a600000000000000000000000040000231000000000000000000000000400001e90000000,true⟩,⟨q99xRead3,q99xRead4⟩⟩,⟨⟨0x04000057d000000000000000000000000400004ed000000000000000000000000400004880000000,true⟩,⟨q99xRead5,q99xRead6⟩⟩,⟨0x04000215555555530000000000000000040002155555555300000000000000000400021555555553,0x040002906906906e0000000000000000040003555555555f0000000000000000040003555555555f⟩,⟨q99xRead7,q99xRead8⟩,⟨⟨q99xRead9,⟨q99xRead10,q99xRead11⟩⟩,⟨q99xRead12,⟨q99xRead13,q99xRead14⟩⟩⟩,⟨q99xRead15,q99xRead16⟩,⟨q99xRead17,q99xRead18⟩,⟨⟨0x04000106b3211a75000000000000000004000111efaac754000000000000000004000119ee4860ac,0x0400010bf89e018300000000000000000400011a70b9d273000000000000000004000124fde7014d⟩,⟨0x040000f4b92c163e0000000000000000040000d95cf779df0000000000000000040000cfa633d38a,0x0400013a9dab8aac000000000000000004000169a6508a9200000000000000000400015981ec2513⟩,⟨0x0400017f07a10d910000000000000000040002299bede21800000000000000000400029bbb6fafa6,0x040001fd6b58c8e000000000000000000400029bbb6fafa70000000000000000040003491ff4b4aa⟩,⟨0x040000cc9059b7f00000000000000000040000e0f95925790000000000000000040000e52346e618,true⟩,⟨0x04000093ab5fe8d000000000000000000400007afff034fc000000000000000004000070047eb8bb,true⟩⟩⟩
theorem q99xContractValid : q99xContract.Valid 3 := ⟨⟨q99xRead1Ok,q99xRead2Ok⟩,⟨q99xRead3Ok,q99xRead4Ok⟩,⟨q99xRead5Ok,q99xRead6Ok⟩,⟨q99xRead7Ok,q99xRead8Ok⟩,⟨⟨q99xRead9Ok,⟨q99xRead10Ok,q99xRead11Ok⟩⟩,⟨q99xRead12Ok,⟨q99xRead13Ok,q99xRead14Ok⟩⟩⟩,⟨q99xRead15Ok,q99xRead16Ok⟩,⟨q99xRead17Ok,q99xRead18Ok⟩⟩
theorem q99xCheck : q99xContract.empty 3 .small q99xInput = true := by decide +kernel
theorem q99xDone  : Solved p12 .small 78 3 q99xInput := q99xContractValid.empty q99xCheck
end FreeOrder.FullInfo.Packed.GenSmall12
