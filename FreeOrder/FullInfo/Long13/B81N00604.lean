import FreeOrder.FullInfo.AuxGrid.Page06
import FreeOrder.FullInfo.AuxGrid.Page08
import FreeOrder.FullInfo.AuxGrid.Page09
import FreeOrder.FullInfo.AuxGrid.Page10
import FreeOrder.FullInfo.AuxGrid.Page12
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.PriceGrid.Page04
import FreeOrder.FullInfo.PriceGrid.Page05
import FreeOrder.FullInfo.PriceGrid.Page06
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.QuickChecks
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenLong13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q235xRead1 : Source := (((Grid.page6144.discount.slice 0 1).append 1 (Grid.page9216.discount.slice 0 1)).append 2 (Grid.page12288.discount.slice 0 1))
private theorem q235xRead1Ok : q235xRead1.Valid 3 Sample.v :=
  (((Grid.verified6144.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified9216.1.slice (i:=0) (m:=1) (by decide +kernel))).append (Grid.verified12288.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q235xRead2 : Source := (((Grid.page7680.discount.slice 0 1).append 1 (Grid.page10752.discount.slice 0 1)).append 2 (Grid.page13824.discount.slice 0 1))
private theorem q235xRead2Ok : q235xRead2.Valid 3 Sample.v :=
  (((Grid.verified7680.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified10752.1.slice (i:=0) (m:=1) (by decide +kernel))).append (Grid.verified13824.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q235xRead3 : Source := (Grid.page1536.discount.pull 3 0x51e3864)
private theorem q235xRead3Ok : q235xRead3.Valid 3 Sample.v :=
  (Grid.verified1536.1.pullFull 3 0x51e3864)
private def q235xRead4 : Source := (Grid.page1536.discount.pull 3 0x5223a65)
private theorem q235xRead4Ok : q235xRead4.Valid 3 Sample.v :=
  (Grid.verified1536.1.pullFull 3 0x5223a65)
private def q235xRead5 : Source := (Grid.page512.discount.pull 3 0x2650217)
private theorem q235xRead5Ok : q235xRead5.Valid 3 Sample.v :=
  (Grid.verified512.1.pullFull 3 0x2650217)
private def q235xRead6 : Source := (Grid.page512.discount.pull 3 0x2690418)
private theorem q235xRead6Ok : q235xRead6.Valid 3 Sample.v :=
  (Grid.verified512.1.pullFull 3 0x2690418)
private def q235xRead7 : Source := (Grid.page0.discount.pull 3 0x0)
private theorem q235xRead7Ok : q235xRead7.Valid 3 Sample.v :=
  (Grid.verified0.1.pullFull 3 0x0)
private def q235xRead8 : Source := (((Grid.page1024.discount.slice 1 1).append 1 (Grid.page2048.discount.slice 195 1)).append 2 (Grid.page3072.discount.slice 338 1))
private theorem q235xRead8Ok : q235xRead8.Valid 3 Sample.v :=
  (((Grid.verified1024.1.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.verified2048.1.slice (i:=195) (m:=1) (by decide +kernel))).append (Grid.verified3072.1.slice (i:=338) (m:=1) (by decide +kernel)))
private def q235xRead9 : Source := (((Grid.aux6400.phi.slice 254 1).append 1 (Grid.aux8448.phi.slice 60 1)).append 2 (Grid.aux10240.phi.slice 173 1))
private theorem q235xRead9Ok : q235xRead9.Valid 3 Sample.phi :=
  (((Grid.certified6400.phi.slice (i:=254) (m:=1) (by decide +kernel)).append (Grid.certified8448.phi.slice (i:=60) (m:=1) (by decide +kernel))).append (Grid.certified10240.phi.slice (i:=173) (m:=1) (by decide +kernel)))
private def q235xRead10 : Source := (((Grid.aux6400.dphi.slice 254 1).append 1 (Grid.aux8448.dphi.slice 60 1)).append 2 (Grid.aux10240.dphi.slice 173 1))
private theorem q235xRead10Ok : q235xRead10.Valid 3 Sample.dphi :=
  (((Grid.certified6400.dphi.slice (i:=254) (m:=1) (by decide +kernel)).append (Grid.certified8448.dphi.slice (i:=60) (m:=1) (by decide +kernel))).append (Grid.certified10240.dphi.slice (i:=173) (m:=1) (by decide +kernel)))
private def q235xRead11 : Source := (((Grid.aux6400.dphi.slice 255 1).append 1 (Grid.aux8448.dphi.slice 61 1)).append 2 (Grid.aux10240.dphi.slice 174 1))
private theorem q235xRead11Ok : q235xRead11.Valid 3 Sample.dphi :=
  (((Grid.certified6400.dphi.slice (i:=255) (m:=1) (by decide +kernel)).append (Grid.certified8448.dphi.slice (i:=61) (m:=1) (by decide +kernel))).append (Grid.certified10240.dphi.slice (i:=174) (m:=1) (by decide +kernel)))
private def q235xRead12 : Source := (((Grid.aux6912.phi.slice 233 1).append 1 (Grid.aux9984.phi.slice 127 1)).append 2 (Grid.aux13056.phi.slice 103 1))
private theorem q235xRead12Ok : q235xRead12.Valid 3 Sample.phi :=
  (((Grid.certified6912.phi.slice (i:=233) (m:=1) (by decide +kernel)).append (Grid.certified9984.phi.slice (i:=127) (m:=1) (by decide +kernel))).append (Grid.certified13056.phi.slice (i:=103) (m:=1) (by decide +kernel)))
private def q235xRead13 : Source := (((Grid.aux6912.dphi.slice 233 1).append 1 (Grid.aux9984.dphi.slice 127 1)).append 2 (Grid.aux13056.dphi.slice 103 1))
private theorem q235xRead13Ok : q235xRead13.Valid 3 Sample.dphi :=
  (((Grid.certified6912.dphi.slice (i:=233) (m:=1) (by decide +kernel)).append (Grid.certified9984.dphi.slice (i:=127) (m:=1) (by decide +kernel))).append (Grid.certified13056.dphi.slice (i:=103) (m:=1) (by decide +kernel)))
private def q235xRead14 : Source := (((Grid.aux6912.dphi.slice 234 1).append 1 (Grid.aux9984.dphi.slice 128 1)).append 2 (Grid.aux13056.dphi.slice 104 1))
private theorem q235xRead14Ok : q235xRead14.Valid 3 Sample.dphi :=
  (((Grid.certified6912.dphi.slice (i:=234) (m:=1) (by decide +kernel)).append (Grid.certified9984.dphi.slice (i:=128) (m:=1) (by decide +kernel))).append (Grid.certified13056.dphi.slice (i:=104) (m:=1) (by decide +kernel)))
private def q235xRead15 : Source := (((Grid.aux6400.sinc.slice 254 1).append 1 (Grid.aux8448.sinc.slice 60 1)).append 2 (Grid.aux10240.sinc.slice 173 1))
private theorem q235xRead15Ok : q235xRead15.Valid 3 Sample.sinc :=
  (((Grid.certified6400.sinc.slice (i:=254) (m:=1) (by decide +kernel)).append (Grid.certified8448.sinc.slice (i:=60) (m:=1) (by decide +kernel))).append (Grid.certified10240.sinc.slice (i:=173) (m:=1) (by decide +kernel)))
private def q235xRead16 : Source := (((Grid.aux6912.sinc.slice 234 1).append 1 (Grid.aux9984.sinc.slice 128 1)).append 2 (Grid.aux13056.sinc.slice 104 1))
private theorem q235xRead16Ok : q235xRead16.Valid 3 Sample.sinc :=
  (((Grid.certified6912.sinc.slice (i:=234) (m:=1) (by decide +kernel)).append (Grid.certified9984.sinc.slice (i:=128) (m:=1) (by decide +kernel))).append (Grid.certified13056.sinc.slice (i:=104) (m:=1) (by decide +kernel)))
private def q235xRead17 : Source := (((Grid.aux6400.th.slice 254 1).append 1 (Grid.aux8448.th.slice 60 1)).append 2 (Grid.aux10240.th.slice 173 1))
private theorem q235xRead17Ok : q235xRead17.Valid 3 Sample.th :=
  (((Grid.certified6400.th.slice (i:=254) (m:=1) (by decide +kernel)).append (Grid.certified8448.th.slice (i:=60) (m:=1) (by decide +kernel))).append (Grid.certified10240.th.slice (i:=173) (m:=1) (by decide +kernel)))
private def q235xRead18 : Source := (((Grid.aux6912.th.slice 234 1).append 1 (Grid.aux9984.th.slice 128 1)).append 2 (Grid.aux13056.th.slice 104 1))
private theorem q235xRead18Ok : q235xRead18.Valid 3 Sample.th :=
  (((Grid.certified6912.th.slice (i:=234) (m:=1) (by decide +kernel)).append (Grid.certified9984.th.slice (i:=128) (m:=1) (by decide +kernel))).append (Grid.certified13056.th.slice (i:=104) (m:=1) (by decide +kernel)))
def q235xInput : Cubes := ⟨⟨⟨0x04000300000000000000000000000000040002400000000000000000000000000400018000000000,true⟩,⟨0x04000360000000000000000000000000040002a0000000000000000000000000040001e000000000,true⟩⟩,⟨⟨0x04000099999999990000000000000000040000999999999900000000000000000400009999999999,true⟩,⟨0x040000b851eb851f0000000000000000040000b851eb851f0000000000000000040000b851eb851f,true⟩⟩,⟨⟨0x0400043cb4aaaaaf00000000000000000400037644aaaaae0000000000000000040002b52b555558,true⟩,⟨0x040006b16955555e0000000000000000040005248955555c0000000000000000040003a256aaaab0,true⟩⟩,⟨⟨0x040000541edad3a2000000000000000004000064b6413c6e00000000000000000400006fed3b418d,true⟩,⟨0x04000080da76e64f000000000000000004000081ce7d3f78000000000000000004000083d316fa0e,true⟩⟩⟩
def q235xContract : ContractData := ⟨⟨q235xRead1,q235xRead2⟩,⟨⟨0x0400007470000000000000000000000004000071c000000000000000000000000400006640000000,true⟩,⟨q235xRead3,q235xRead4⟩⟩,⟨⟨0x04000029900000000000000000000000040000281000000000000000000000000400002170000000,true⟩,⟨q235xRead5,q235xRead6⟩⟩,⟨0x040001638e38e38d0000000000000000040001638e38e38d0000000000000000040001638e38e38d,0x040001aaaaaaaaad0000000000000000040001aaaaaaaaad0000000000000000040001aaaaaaaaad⟩,⟨q235xRead7,q235xRead8⟩,⟨⟨q235xRead9,⟨q235xRead10,q235xRead11⟩⟩,⟨q235xRead12,⟨q235xRead13,q235xRead14⟩⟩⟩,⟨q235xRead15,q235xRead16⟩,⟨q235xRead17,q235xRead18⟩,⟨⟨0x04000100000000000000000000000000040001000000000000000000000000000400010000000000,0x04000100000000000000000000000000040001000000000000000000000000000400010000000000⟩,⟨0x040000b1c71c71c50000000000000000040000b1c71c71c50000000000000000040000b1c71c71c5,0x040001295b560f5300000000000000000400010e58f955590000000000000000040000efe700c239⟩,⟨0x0400002fcfa0f02c00000000000000000400003e394fdf050000000000000000040000580dd0d598,0x0400003c6b111b89000000000000000004000049f22dc2ab00000000000000000400005e8ba28d0c⟩,⟨0x04000000000000000000000000000000040000000000000000000000000000000400000000000000,true⟩,⟨0x040001575aaa6e7c00000000000000000400013da66400a90000000000000000040001187fb9f930,true⟩⟩⟩
theorem q235xContractValid : q235xContract.Valid 3 := ⟨⟨q235xRead1Ok,q235xRead2Ok⟩,⟨q235xRead3Ok,q235xRead4Ok⟩,⟨q235xRead5Ok,q235xRead6Ok⟩,⟨q235xRead7Ok,q235xRead8Ok⟩,⟨⟨q235xRead9Ok,⟨q235xRead10Ok,q235xRead11Ok⟩⟩,⟨q235xRead12Ok,⟨q235xRead13Ok,q235xRead14Ok⟩⟩⟩,⟨q235xRead15Ok,q235xRead16Ok⟩,⟨q235xRead17Ok,q235xRead18Ok⟩⟩
theorem q235xCheck : Quick.ContractData.empty q235xContract 3 .long q235xInput = true := by decide +kernel
theorem q235xDone  : Solved p13 .long 81 3 q235xInput := Quick.empty q235xContractValid q235xCheck
end FreeOrder.FullInfo.Packed.GenLong13
