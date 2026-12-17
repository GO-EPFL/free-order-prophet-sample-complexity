import FreeOrder.FullInfo.AuxGrid.Page03
import FreeOrder.FullInfo.AuxGrid.Page05
import FreeOrder.FullInfo.AuxGrid.Page08
import FreeOrder.FullInfo.AuxGrid.Page09
import FreeOrder.FullInfo.AuxGrid.Page10
import FreeOrder.FullInfo.AuxGrid.Page13
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.PriceGrid.Page05
import FreeOrder.FullInfo.PriceGrid.Page06
import FreeOrder.FullInfo.PriceGrid.Page07
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.QuickChecks
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenLong13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q61xRead1 : Source := (((Grid.page3072.discount.slice 0 1).append 1 (Grid.page11264.discount.pull 2 0x20100)).append 3 (Grid.page14336.discount.slice 256 1))
private theorem q61xRead1Ok : q61xRead1.Valid 4 Sample.v :=
  (((Grid.verified3072.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified11264.1.pullFull 2 0x20100)).append (Grid.verified14336.1.slice (i:=256) (m:=1) (by decide +kernel)))
private def q61xRead2 : Source := (((Grid.page3584.discount.slice 256 1).append 1 (Grid.page12288.discount.pull 2 0x0)).append 3 (Grid.page15360.discount.slice 0 1))
private theorem q61xRead2Ok : q61xRead2.Valid 4 Sample.v :=
  (((Grid.verified3584.1.slice (i:=256) (m:=1) (by decide +kernel)).append (Grid.verified12288.1.pullFull 2 0x0)).append (Grid.verified15360.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q61xRead3 : Source := (((Grid.page1024.discount.slice 152 1).append 1 (Grid.page1536.discount.pull 2 0x4d42)).append 3 (Grid.page1024.discount.slice 312 1))
private theorem q61xRead3Ok : q61xRead3.Valid 4 Sample.v :=
  (((Grid.verified1024.1.slice (i:=152) (m:=1) (by decide +kernel)).append (Grid.verified1536.1.pullFull 2 0x4d42)).append (Grid.verified1024.1.slice (i:=312) (m:=1) (by decide +kernel)))
private def q61xRead4 : Source := (((Grid.page1024.discount.slice 153 1).append 1 (Grid.page1536.discount.pull 2 0x4f43)).append 3 (Grid.page1024.discount.slice 313 1))
private theorem q61xRead4Ok : q61xRead4.Valid 4 Sample.v :=
  (((Grid.verified1024.1.slice (i:=153) (m:=1) (by decide +kernel)).append (Grid.verified1536.1.pullFull 2 0x4f43)).append (Grid.verified1024.1.slice (i:=313) (m:=1) (by decide +kernel)))
private def q61xRead5 : Source := (((Grid.page0.discount.slice 119 1).append 1 (Grid.page512.discount.slice 150 1)).append 2 (Grid.page1024.discount.pull 2 0x2609))
private theorem q61xRead5Ok : q61xRead5.Valid 4 Sample.v :=
  (((Grid.verified0.1.slice (i:=119) (m:=1) (by decide +kernel)).append (Grid.verified512.1.slice (i:=150) (m:=1) (by decide +kernel))).append (Grid.verified1024.1.pullFull 2 0x2609))
private def q61xRead6 : Source := (((Grid.page0.discount.slice 120 1).append 1 (Grid.page512.discount.slice 151 1)).append 2 (Grid.page1024.discount.pull 2 0x280a))
private theorem q61xRead6Ok : q61xRead6.Valid 4 Sample.v :=
  (((Grid.verified0.1.slice (i:=120) (m:=1) (by decide +kernel)).append (Grid.verified512.1.slice (i:=151) (m:=1) (by decide +kernel))).append (Grid.verified1024.1.pullFull 2 0x280a))
private def q61xRead7 : Source := (((Grid.page0.discount.slice 0 1).append 1 (Grid.page3072.discount.slice 53 1)).append 2 (Grid.page0.discount.pull 2 0x36909))
private theorem q61xRead7Ok : q61xRead7.Valid 4 Sample.v :=
  (((Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified3072.1.slice (i:=53) (m:=1) (by decide +kernel))).append (Grid.verified0.1.pullFull 2 0x36909))
private def q61xRead8 : Source := (((Grid.page0.discount.slice 269 1).append 1 (Grid.page6656.discount.slice 149 1)).append 2 ((Grid.page3072.discount.slice 306 1).append 1 (Grid.page5120.discount.slice 412 1)))
private theorem q61xRead8Ok : q61xRead8.Valid 4 Sample.v :=
  (((Grid.verified0.1.slice (i:=269) (m:=1) (by decide +kernel)).append (Grid.verified6656.1.slice (i:=149) (m:=1) (by decide +kernel))).append ((Grid.verified3072.1.slice (i:=306) (m:=1) (by decide +kernel)).append (Grid.verified5120.1.slice (i:=412) (m:=1) (by decide +kernel))))
private def q61xRead9 : Source := (((Grid.aux3328.phi.slice 242 1).append 1 (Grid.aux5376.phi.slice 106 1)).append 2 ((Grid.aux8704.phi.slice 205 1).append 1 (Grid.aux9728.phi.slice 99 1)))
private theorem q61xRead9Ok : q61xRead9.Valid 4 Sample.phi :=
  (((Grid.certified3328.phi.slice (i:=242) (m:=1) (by decide +kernel)).append (Grid.certified5376.phi.slice (i:=106) (m:=1) (by decide +kernel))).append ((Grid.certified8704.phi.slice (i:=205) (m:=1) (by decide +kernel)).append (Grid.certified9728.phi.slice (i:=99) (m:=1) (by decide +kernel))))
private def q61xRead10 : Source := (((Grid.aux3328.dphi.slice 242 1).append 1 (Grid.aux5376.dphi.slice 106 1)).append 2 ((Grid.aux8704.dphi.slice 205 1).append 1 (Grid.aux9728.dphi.slice 99 1)))
private theorem q61xRead10Ok : q61xRead10.Valid 4 Sample.dphi :=
  (((Grid.certified3328.dphi.slice (i:=242) (m:=1) (by decide +kernel)).append (Grid.certified5376.dphi.slice (i:=106) (m:=1) (by decide +kernel))).append ((Grid.certified8704.dphi.slice (i:=205) (m:=1) (by decide +kernel)).append (Grid.certified9728.dphi.slice (i:=99) (m:=1) (by decide +kernel))))
private def q61xRead11 : Source := (((Grid.aux3328.dphi.slice 243 1).append 1 (Grid.aux5376.dphi.slice 107 1)).append 2 ((Grid.aux8704.dphi.slice 206 1).append 1 (Grid.aux9728.dphi.slice 100 1)))
private theorem q61xRead11Ok : q61xRead11.Valid 4 Sample.dphi :=
  (((Grid.certified3328.dphi.slice (i:=243) (m:=1) (by decide +kernel)).append (Grid.certified5376.dphi.slice (i:=107) (m:=1) (by decide +kernel))).append ((Grid.certified8704.dphi.slice (i:=206) (m:=1) (by decide +kernel)).append (Grid.certified9728.dphi.slice (i:=100) (m:=1) (by decide +kernel))))
private def q61xRead12 : Source := (((Grid.aux3584.phi.slice 137 1).append 1 (Grid.aux8192.phi.slice 202 1)).append 2 ((Grid.aux11008.phi.slice 247 1).append 1 (Grid.aux14080.phi.slice 75 1)))
private theorem q61xRead12Ok : q61xRead12.Valid 4 Sample.phi :=
  (((Grid.certified3584.phi.slice (i:=137) (m:=1) (by decide +kernel)).append (Grid.certified8192.phi.slice (i:=202) (m:=1) (by decide +kernel))).append ((Grid.certified11008.phi.slice (i:=247) (m:=1) (by decide +kernel)).append (Grid.certified14080.phi.slice (i:=75) (m:=1) (by decide +kernel))))
private def q61xRead13 : Source := (((Grid.aux3584.dphi.slice 137 1).append 1 (Grid.aux8192.dphi.slice 202 1)).append 2 ((Grid.aux11008.dphi.slice 247 1).append 1 (Grid.aux14080.dphi.slice 75 1)))
private theorem q61xRead13Ok : q61xRead13.Valid 4 Sample.dphi :=
  (((Grid.certified3584.dphi.slice (i:=137) (m:=1) (by decide +kernel)).append (Grid.certified8192.dphi.slice (i:=202) (m:=1) (by decide +kernel))).append ((Grid.certified11008.dphi.slice (i:=247) (m:=1) (by decide +kernel)).append (Grid.certified14080.dphi.slice (i:=75) (m:=1) (by decide +kernel))))
private def q61xRead14 : Source := (((Grid.aux3584.dphi.slice 138 1).append 1 (Grid.aux8192.dphi.slice 203 1)).append 2 ((Grid.aux11008.dphi.slice 248 1).append 1 (Grid.aux14080.dphi.slice 76 1)))
private theorem q61xRead14Ok : q61xRead14.Valid 4 Sample.dphi :=
  (((Grid.certified3584.dphi.slice (i:=138) (m:=1) (by decide +kernel)).append (Grid.certified8192.dphi.slice (i:=203) (m:=1) (by decide +kernel))).append ((Grid.certified11008.dphi.slice (i:=248) (m:=1) (by decide +kernel)).append (Grid.certified14080.dphi.slice (i:=76) (m:=1) (by decide +kernel))))
private def q61xRead15 : Source := (((Grid.aux3328.sinc.slice 242 1).append 1 (Grid.aux5376.sinc.slice 106 1)).append 2 ((Grid.aux8704.sinc.slice 205 1).append 1 (Grid.aux9728.sinc.slice 99 1)))
private theorem q61xRead15Ok : q61xRead15.Valid 4 Sample.sinc :=
  (((Grid.certified3328.sinc.slice (i:=242) (m:=1) (by decide +kernel)).append (Grid.certified5376.sinc.slice (i:=106) (m:=1) (by decide +kernel))).append ((Grid.certified8704.sinc.slice (i:=205) (m:=1) (by decide +kernel)).append (Grid.certified9728.sinc.slice (i:=99) (m:=1) (by decide +kernel))))
private def q61xRead16 : Source := (((Grid.aux3584.sinc.slice 138 1).append 1 (Grid.aux8192.sinc.slice 203 1)).append 2 ((Grid.aux11008.sinc.slice 248 1).append 1 (Grid.aux14080.sinc.slice 76 1)))
private theorem q61xRead16Ok : q61xRead16.Valid 4 Sample.sinc :=
  (((Grid.certified3584.sinc.slice (i:=138) (m:=1) (by decide +kernel)).append (Grid.certified8192.sinc.slice (i:=203) (m:=1) (by decide +kernel))).append ((Grid.certified11008.sinc.slice (i:=248) (m:=1) (by decide +kernel)).append (Grid.certified14080.sinc.slice (i:=76) (m:=1) (by decide +kernel))))
private def q61xRead17 : Source := (((Grid.aux3328.th.slice 242 1).append 1 (Grid.aux5376.th.slice 106 1)).append 2 ((Grid.aux8704.th.slice 205 1).append 1 (Grid.aux9728.th.slice 99 1)))
private theorem q61xRead17Ok : q61xRead17.Valid 4 Sample.th :=
  (((Grid.certified3328.th.slice (i:=242) (m:=1) (by decide +kernel)).append (Grid.certified5376.th.slice (i:=106) (m:=1) (by decide +kernel))).append ((Grid.certified8704.th.slice (i:=205) (m:=1) (by decide +kernel)).append (Grid.certified9728.th.slice (i:=99) (m:=1) (by decide +kernel))))
private def q61xRead18 : Source := (((Grid.aux3584.th.slice 138 1).append 1 (Grid.aux8192.th.slice 203 1)).append 2 ((Grid.aux11008.th.slice 248 1).append 1 (Grid.aux14080.th.slice 76 1)))
private theorem q61xRead18Ok : q61xRead18.Valid 4 Sample.th :=
  (((Grid.certified3584.th.slice (i:=138) (m:=1) (by decide +kernel)).append (Grid.certified8192.th.slice (i:=203) (m:=1) (by decide +kernel))).append ((Grid.certified11008.th.slice (i:=248) (m:=1) (by decide +kernel)).append (Grid.certified14080.th.slice (i:=76) (m:=1) (by decide +kernel))))
def q61xInput : Cubes := ⟨⟨⟨0x04000390000000000000000000000000040002d0000000000000000000000000040002d0000000000000000000000000040000c000000000,true⟩,⟨0x040003c00000000000000000000000000400030000000000000000000000000004000300000000000000000000000000040000f000000000,true⟩⟩,⟨⟨0x0400007ae147ae1400000000000000000400008a3d70a3d6000000000000000004000099999999990000000000000000040000a8f5c28f5c,true⟩,⟨0x0400009999999999000000000000000004000099999999990000000000000000040000b851eb851f0000000000000000040000b851eb851f,true⟩⟩,⟨⟨0x040004ff9c2aaab00000000000000000040004073cd5555900000000000000000400023b2255555700000000000000000400015220555556,true⟩,⟨0x040005c283aaaab1000000000000000004000498350000050000000000000000040002d8b38000020000000000000000040001839aaaaaad,true⟩⟩,⟨⟨0x04000039d0acbf170000000000000000040000555559bd830000000000000000040000271e9fd20100000000000000000400004592a71034,true⟩,⟨0x0400005d5591d2b3000000000000000004000081ce7d3f780000000000000000040000509210914d0000000000000000040000536e9c6bdd,true⟩⟩⟩
def q61xContract : ContractData := ⟨⟨q61xRead1,q61xRead2⟩,⟨⟨0x0400005380000000000000000000000004000062600000000000000000000000040000742000000000000000000000000400004980000000,true⟩,⟨q61xRead3,q61xRead4⟩⟩,⟨⟨0x0400004130000000000000000000000004000040900000000000000000000000040000296000000000000000000000000400000770000000,true⟩,⟨q61xRead5,q61xRead6⟩⟩,⟨0x040001aaaaaaaaac0000000000000000040001aaaaaaaaac0000000000000000040001638e38e38d0000000000000000040001638e38e38d,0x04000215555555580000000000000000040001da12f684c20000000000000000040001aaaaaaaaad000000000000000004000183e0f83e10⟩,⟨q61xRead7,q61xRead8⟩,⟨⟨q61xRead9,⟨q61xRead10,q61xRead11⟩⟩,⟨q61xRead12,⟨q61xRead13,q61xRead14⟩⟩⟩,⟨q61xRead15,q61xRead16⟩,⟨q61xRead17,q61xRead18⟩,⟨⟨0x040001126a4efe9600000000000000000400013ce437561b0000000000000000040001099307844600000000000000000400010000000000,0x04000535375518e700000000000000000400083d347842d50000000000000000040001471c74447900000000000000000400010000000000⟩,⟨0x040000e0b1a9a68f0000000000000000040000dc3b624da500000000000000000400008d66d8173e0000000000000000040000b1c71c71c5,0x040001a7997bd1dc0000000000000000040001499866de4a0000000000000000040000d1186b74c70000000000000000040000c8508a6967⟩,⟨0x0400002c7221571a000000000000000004000037b7d43b70000000000000000004000059ef738d870000000000000000040000b9fcd8a4f5,0x040000333731ce0d00000000000000000400003f8d02bab0000000000000000004000072bf43dae50000000000000000040000c1d2315221⟩,⟨0x0400000000000000000000000000000004000000000000000000000000000000040000b70505e19e00000000000000000400000000000000,true⟩,⟨0x0400016a2352227c00000000000000000400014bf3f1dc4b00000000000000000400011d6a5d92a00000000000000000040000ce08367b32,true⟩⟩⟩
theorem q61xContractValid : q61xContract.Valid 4 := ⟨⟨q61xRead1Ok,q61xRead2Ok⟩,⟨q61xRead3Ok,q61xRead4Ok⟩,⟨q61xRead5Ok,q61xRead6Ok⟩,⟨q61xRead7Ok,q61xRead8Ok⟩,⟨⟨q61xRead9Ok,⟨q61xRead10Ok,q61xRead11Ok⟩⟩,⟨q61xRead12Ok,⟨q61xRead13Ok,q61xRead14Ok⟩⟩⟩,⟨q61xRead15Ok,q61xRead16Ok⟩,⟨q61xRead17Ok,q61xRead18Ok⟩⟩
theorem q61xCheck : Quick.ContractData.empty q61xContract 4 .long q61xInput = true := by decide +kernel
theorem q61xDone  : Solved p13 .long 77 4 q61xInput := Quick.empty q61xContractValid q61xCheck
end FreeOrder.FullInfo.Packed.GenLong13
