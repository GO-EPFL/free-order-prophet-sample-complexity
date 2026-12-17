import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.AuxGrid.Page01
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
private def q40xRead1 : Source := (((Grid.page4096.discount.slice 128 1).append 1 (Grid.page4608.discount.pull 2 0x30000)).append 3 (Grid.page6144.discount.slice 384 1))
private theorem q40xRead1Ok : q40xRead1.Valid 4 Sample.v :=
  (((Grid.verified4096.1.slice (i:=128) (m:=1) (by decide +kernel)).append (Grid.verified4608.1.pullFull 2 0x30000)).append (Grid.verified6144.1.slice (i:=384) (m:=1) (by decide +kernel)))
private def q40xRead2 : Source := (((Grid.page4608.discount.pull 2 0x30000).append 2 (Grid.page5120.discount.slice 256 1)).append 3 (Grid.page6656.discount.slice 256 1))
private theorem q40xRead2Ok : q40xRead2.Valid 4 Sample.v :=
  (((Grid.verified4608.1.pullFull 2 0x30000).append (Grid.verified5120.1.slice (i:=256) (m:=1) (by decide +kernel))).append (Grid.verified6656.1.slice (i:=256) (m:=1) (by decide +kernel)))
private def q40xRead3 : Source := (Grid.page512.discount.pull 4 0xb73895a70)
private theorem q40xRead3Ok : q40xRead3.Valid 4 Sample.v :=
  (Grid.verified512.1.pullFull 4 0xb73895a70)
private def q40xRead4 : Source := (Grid.page512.discount.pull 4 0xb7b8d5c71)
private theorem q40xRead4Ok : q40xRead4.Valid 4 Sample.v :=
  (Grid.verified512.1.pullFull 4 0xb7b8d5c71)
private def q40xRead5 : Source := ((Grid.page512.discount.slice 509 1).append 1 (Grid.page1024.discount.pull 3 0x4d91048))
private theorem q40xRead5Ok : q40xRead5.Valid 4 Sample.v :=
  ((Grid.verified512.1.slice (i:=509) (m:=1) (by decide +kernel)).append (Grid.verified1024.1.pullFull 3 0x4d91048))
private def q40xRead6 : Source := ((Grid.page512.discount.slice 510 1).append 1 (Grid.page1024.discount.pull 3 0x4dd1249))
private theorem q40xRead6Ok : q40xRead6.Valid 4 Sample.v :=
  ((Grid.verified512.1.slice (i:=510) (m:=1) (by decide +kernel)).append (Grid.verified1024.1.pullFull 3 0x4dd1249))
private def q40xRead7 : Source := (((Grid.page3072.discount.pull 2 0x3ae57).append 2 (Grid.page3584.discount.slice 343 1)).append 3 (Grid.page5120.discount.slice 302 1))
private theorem q40xRead7Ok : q40xRead7.Valid 4 Sample.v :=
  (((Grid.verified3072.1.pullFull 2 0x3ae57).append (Grid.verified3584.1.slice (i:=343) (m:=1) (by decide +kernel))).append (Grid.verified5120.1.slice (i:=302) (m:=1) (by decide +kernel)))
private def q40xRead8 : Source := (((Grid.page3584.discount.slice 342 1).append 1 (Grid.page4096.discount.slice 157 1)).append 2 ((Grid.page4608.discount.slice 29 1).append 1 (Grid.page5632.discount.slice 402 1)))
private theorem q40xRead8Ok : q40xRead8.Valid 4 Sample.v :=
  (((Grid.verified3584.1.slice (i:=342) (m:=1) (by decide +kernel)).append (Grid.verified4096.1.slice (i:=157) (m:=1) (by decide +kernel))).append ((Grid.verified4608.1.slice (i:=29) (m:=1) (by decide +kernel)).append (Grid.verified5632.1.slice (i:=402) (m:=1) (by decide +kernel))))
private def q40xRead9 : Source := ((Grid.aux512.phi.pull 3 0x389c4a9).append 3 (Grid.aux768.phi.slice 110 1))
private theorem q40xRead9Ok : q40xRead9.Valid 4 Sample.phi :=
  ((Grid.certified512.phi.short 3 0x389c4a9 (by decide +kernel)).append (Grid.certified768.phi.slice (i:=110) (m:=1) (by decide +kernel)))
private def q40xRead10 : Source := ((Grid.aux512.dphi.pull 3 0x389c4a9).append 3 (Grid.aux768.dphi.slice 110 1))
private theorem q40xRead10Ok : q40xRead10.Valid 4 Sample.dphi :=
  ((Grid.certified512.dphi.short 3 0x389c4a9 (by decide +kernel)).append (Grid.certified768.dphi.slice (i:=110) (m:=1) (by decide +kernel)))
private def q40xRead11 : Source := ((Grid.aux512.dphi.pull 3 0x38dc6aa).append 3 (Grid.aux768.dphi.slice 111 1))
private theorem q40xRead11Ok : q40xRead11.Valid 4 Sample.dphi :=
  ((Grid.certified512.dphi.short 3 0x38dc6aa (by decide +kernel)).append (Grid.certified768.dphi.slice (i:=111) (m:=1) (by decide +kernel)))
private def q40xRead12 : Source := (Grid.aux1024.phi.pull 4 0x288a05028)
private theorem q40xRead12Ok : q40xRead12.Valid 4 Sample.phi :=
  (Grid.certified1024.phi.short 4 0x288a05028 (by decide +kernel))
private def q40xRead13 : Source := (Grid.aux1024.dphi.pull 4 0x288a05028)
private theorem q40xRead13Ok : q40xRead13.Valid 4 Sample.dphi :=
  (Grid.certified1024.dphi.short 4 0x288a05028 (by decide +kernel))
private def q40xRead14 : Source := (Grid.aux1024.dphi.pull 4 0x290a45229)
private theorem q40xRead14Ok : q40xRead14.Valid 4 Sample.dphi :=
  (Grid.certified1024.dphi.short 4 0x290a45229 (by decide +kernel))
private def q40xRead15 : Source := ((Grid.aux512.sinc.pull 3 0x389c4a9).append 3 (Grid.aux768.sinc.slice 110 1))
private theorem q40xRead15Ok : q40xRead15.Valid 4 Sample.sinc :=
  ((Grid.certified512.sinc.short 3 0x389c4a9 (by decide +kernel)).append (Grid.certified768.sinc.slice (i:=110) (m:=1) (by decide +kernel)))
private def q40xRead16 : Source := (Grid.aux1024.sinc.pull 4 0x290a45229)
private theorem q40xRead16Ok : q40xRead16.Valid 4 Sample.sinc :=
  (Grid.certified1024.sinc.short 4 0x290a45229 (by decide +kernel))
private def q40xRead17 : Source := ((Grid.aux512.th.pull 3 0x389c4a9).append 3 (Grid.aux768.th.slice 110 1))
private theorem q40xRead17Ok : q40xRead17.Valid 4 Sample.th :=
  ((Grid.certified512.th.short 3 0x389c4a9 (by decide +kernel)).append (Grid.certified768.th.slice (i:=110) (m:=1) (by decide +kernel)))
private def q40xRead18 : Source := (Grid.aux1024.th.pull 4 0x290a45229)
private theorem q40xRead18Ok : q40xRead18.Valid 4 Sample.th :=
  (Grid.certified1024.th.short 4 0x290a45229 (by decide +kernel))
def q40xInput : Cubes := ⟨⟨⟨0x0400019800000000000000000000000004000138000000000000000000000000040001200000000000000000000000000400010800000000,true⟩,⟨0x040001b000000000000000000000000004000150000000000000000000000000040001380000000000000000000000000400012000000000,true⟩⟩,⟨⟨0x04000063d70a3d70000000000000000004000063d70a3d70000000000000000004000063d70a3d70000000000000000004000063d70a3d70,true⟩,⟨0x0400007ae147ae1500000000000000000400007ae147ae1500000000000000000400007ae147ae1500000000000000000400007ae147ae15,true⟩⟩,⟨⟨0x0400007984ffffff000000000000000004000076612aaaaa000000000000000004000076612aaaaa00000000000000000400006d43d55554,true⟩,⟨0x0400008feed5555400000000000000000400008a9caaaaaa00000000000000000400008a9caaaaaa00000000000000000400008a9caaaaaa,true⟩⟩,⟨⟨0x0400006774f92b7e0000000000000000040000490532cf22000000000000000004000030f58c5fb500000000000000000400002240688207,true⟩,⟨0x04000086f3a75a750000000000000000040000618076e8f90000000000000000040000490532cf22000000000000000004000038e2b45867,true⟩⟩⟩
def q40xContract : ContractData := ⟨⟨q40xRead1,q40xRead2⟩,⟨⟨0x04000036e000000000000000000000000400002e2000000000000000000000000400002ad000000000000000000000000400002700000000,true⟩,⟨q40xRead3,q40xRead4⟩⟩,⟨⟨0x0400005360000000000000000000000004000048800000000000000000000000040000448000000000000000000000000400003fd0000000,true⟩,⟨q40xRead5,q40xRead6⟩⟩,⟨0x0400021555555553000000000000000004000215555555530000000000000000040002155555555300000000000000000400021555555553,0x040002906906906e0000000000000000040002906906906e0000000000000000040002906906906e0000000000000000040002906906906e⟩,⟨q40xRead7,q40xRead8⟩,⟨⟨q40xRead9,⟨q40xRead10,q40xRead11⟩⟩,⟨q40xRead12,⟨q40xRead13,q40xRead14⟩⟩⟩,⟨q40xRead15,q40xRead16⟩,⟨q40xRead17,q40xRead18⟩,⟨⟨0x0400010e31c9347b00000000000000000400011daed06b92000000000000000004000124ae772c3100000000000000000400012c212e9213,0x040001138244277d00000000000000000400012c18f352b800000000000000000400013726a0e2310000000000000000040001459e222114⟩,⟨0x040000e8b2eabfef0000000000000000040000d0e54ba8520000000000000000040000c9abbb50ad0000000000000000040000c1e70f6ecf,0x04000126feeb90e700000000000000000400010cf62efa2a0000000000000000040001047d8c37fc0000000000000000040000fc44147214⟩,⟨0x040001c752b990ce0000000000000000040001d8cd45f49c0000000000000000040001d8cd45f49c0000000000000000040001d8cd45f49c,0x0400021b4de382c60000000000000000040002299bede2190000000000000000040002299bede219000000000000000004000257ca2635c2⟩,⟨0x040000cf6bc542560000000000000000040000d87aa92ea20000000000000000040000dc6e0b54c20000000000000000040000e17efc1497,true⟩,⟨0x040000877955e7bd0000000000000000040000850548b5410000000000000000040000850548b5410000000000000000040000850c19eb5a,true⟩⟩⟩
theorem q40xContractValid : q40xContract.Valid 4 := ⟨⟨q40xRead1Ok,q40xRead2Ok⟩,⟨q40xRead3Ok,q40xRead4Ok⟩,⟨q40xRead5Ok,q40xRead6Ok⟩,⟨q40xRead7Ok,q40xRead8Ok⟩,⟨⟨q40xRead9Ok,⟨q40xRead10Ok,q40xRead11Ok⟩⟩,⟨q40xRead12Ok,⟨q40xRead13Ok,q40xRead14Ok⟩⟩⟩,⟨q40xRead15Ok,q40xRead16Ok⟩,⟨q40xRead17Ok,q40xRead18Ok⟩⟩
theorem q40xCheck : q40xContract.empty 4 .small q40xInput = true := by decide +kernel
theorem q40xDone  : Solved p12 .small 76 4 q40xInput := q40xContractValid.empty q40xCheck
end FreeOrder.FullInfo.Packed.GenSmall12
