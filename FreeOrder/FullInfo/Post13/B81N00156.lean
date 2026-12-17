import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.AuxGrid.Page05
import FreeOrder.FullInfo.AuxGrid.Page07
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.PriceGrid.Page04
import FreeOrder.FullInfo.PriceGrid.Page05
import FreeOrder.FullInfo.PriceGrid.Page06
import FreeOrder.FullInfo.PriceGrid.Page07
import FreeOrder.FullInfo.PriceGrid.Page08
import FreeOrder.FullInfo.PriceGrid.Page09
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q108xRead1 : Source := ((((Grid.page12288.discount.slice 0 1).append 1 (Grid.page13824.discount.slice 0 1)).append 2 ((Grid.page15360.discount.slice 0 1).append 1 (Grid.page16896.discount.slice 0 1))).append 4 (Grid.page7680.discount.slice 0 1))
private theorem q108xRead1Ok : q108xRead1.Valid 5 Sample.v :=
  ((((Grid.verified12288.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified13824.1.slice (i:=0) (m:=1) (by decide +kernel))).append ((Grid.verified15360.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified16896.1.slice (i:=0) (m:=1) (by decide +kernel)))).append (Grid.verified7680.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q108xRead2 : Source := ((((Grid.page13824.discount.slice 0 1).append 1 (Grid.page15360.discount.slice 0 1)).append 2 ((Grid.page16896.discount.slice 0 1).append 1 (Grid.page18432.discount.slice 0 1))).append 4 (Grid.page8192.discount.slice 256 1))
private theorem q108xRead2Ok : q108xRead2.Valid 5 Sample.v :=
  ((((Grid.verified13824.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified15360.1.slice (i:=0) (m:=1) (by decide +kernel))).append ((Grid.verified16896.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified18432.1.slice (i:=0) (m:=1) (by decide +kernel)))).append (Grid.verified8192.1.slice (i:=256) (m:=1) (by decide +kernel)))
private def q108xRead3 : Source := (Grid.page1024.discount.pull 5 0xe09d4e66d31)
private theorem q108xRead3Ok : q108xRead3.Valid 5 Sample.v :=
  (Grid.verified1024.1.pullFull 5 0xe09d4e66d31)
private def q108xRead4 : Source := (Grid.page1024.discount.pull 5 0xe19dcea6f32)
private theorem q108xRead4Ok : q108xRead4.Valid 5 Sample.v :=
  (Grid.verified1024.1.pullFull 5 0xe19dcea6f32)
private def q108xRead5 : Source := (Grid.page512.discount.pull 5 0x1c75027d3a99)
private theorem q108xRead5Ok : q108xRead5.Valid 5 Sample.v :=
  (Grid.verified512.1.pullFull 5 0x1c75027d3a99)
private def q108xRead6 : Source := (Grid.page512.discount.pull 5 0x1c850a813c9a)
private theorem q108xRead6Ok : q108xRead6.Valid 5 Sample.v :=
  (Grid.verified512.1.pullFull 5 0x1c850a813c9a)
private def q108xRead7 : Source := ((((Grid.page6656.discount.slice 296 1).append 1 (Grid.page8192.discount.slice 296 1)).append 2 ((Grid.page9216.discount.slice 233 1).append 1 (Grid.page10752.discount.slice 233 1))).append 4 (Grid.page0.discount.slice 199 1))
private theorem q108xRead7Ok : q108xRead7.Valid 5 Sample.v :=
  ((((Grid.verified6656.1.slice (i:=296) (m:=1) (by decide +kernel)).append (Grid.verified8192.1.slice (i:=296) (m:=1) (by decide +kernel))).append ((Grid.verified9216.1.slice (i:=233) (m:=1) (by decide +kernel)).append (Grid.verified10752.1.slice (i:=233) (m:=1) (by decide +kernel)))).append (Grid.verified0.1.slice (i:=199) (m:=1) (by decide +kernel)))
private def q108xRead8 : Source := ((((Grid.page11776.discount.slice 81 1).append 1 (Grid.page13312.discount.slice 81 1)).append 2 ((Grid.page14848.discount.slice 81 1).append 1 (Grid.page16384.discount.slice 81 1))).append 4 (Grid.page3072.discount.slice 52 1))
private theorem q108xRead8Ok : q108xRead8.Valid 5 Sample.v :=
  ((((Grid.verified11776.1.slice (i:=81) (m:=1) (by decide +kernel)).append (Grid.verified13312.1.slice (i:=81) (m:=1) (by decide +kernel))).append ((Grid.verified14848.1.slice (i:=81) (m:=1) (by decide +kernel)).append (Grid.verified16384.1.slice (i:=81) (m:=1) (by decide +kernel)))).append (Grid.verified3072.1.slice (i:=52) (m:=1) (by decide +kernel)))
private def q108xRead9 : Source := ((Grid.aux1792.phi.pull 4 0x572b95cae).append 4 (Grid.aux5120.phi.slice 203 1))
private theorem q108xRead9Ok : q108xRead9.Valid 5 Sample.phi :=
  ((Grid.certified1792.phi.short 4 0x572b95cae (by decide +kernel)).append (Grid.certified5120.phi.slice (i:=203) (m:=1) (by decide +kernel)))
private def q108xRead10 : Source := ((Grid.aux1792.dphi.pull 4 0x572b95cae).append 4 (Grid.aux5120.dphi.slice 203 1))
private theorem q108xRead10Ok : q108xRead10.Valid 5 Sample.dphi :=
  ((Grid.certified1792.dphi.short 4 0x572b95cae (by decide +kernel)).append (Grid.certified5120.dphi.slice (i:=203) (m:=1) (by decide +kernel)))
private def q108xRead11 : Source := ((Grid.aux1792.dphi.pull 4 0x57abd5eaf).append 4 (Grid.aux5120.dphi.slice 204 1))
private theorem q108xRead11Ok : q108xRead11.Valid 5 Sample.dphi :=
  ((Grid.certified1792.dphi.short 4 0x57abd5eaf (by decide +kernel)).append (Grid.certified5120.dphi.slice (i:=204) (m:=1) (by decide +kernel)))
private def q108xRead12 : Source := (((Grid.aux5120.phi.pull 2 0x1aed7).append 2 (Grid.aux5888.phi.pull 2 0x2c16)).append 4 (Grid.aux7424.phi.slice 57 1))
private theorem q108xRead12Ok : q108xRead12.Valid 5 Sample.phi :=
  (((Grid.certified5120.phi.short 2 0x1aed7 (by decide +kernel)).append (Grid.certified5888.phi.short 2 0x2c16 (by decide +kernel))).append (Grid.certified7424.phi.slice (i:=57) (m:=1) (by decide +kernel)))
private def q108xRead13 : Source := (((Grid.aux5120.dphi.pull 2 0x1aed7).append 2 (Grid.aux5888.dphi.pull 2 0x2c16)).append 4 (Grid.aux7424.dphi.slice 57 1))
private theorem q108xRead13Ok : q108xRead13.Valid 5 Sample.dphi :=
  (((Grid.certified5120.dphi.short 2 0x1aed7 (by decide +kernel)).append (Grid.certified5888.dphi.short 2 0x2c16 (by decide +kernel))).append (Grid.certified7424.dphi.slice (i:=57) (m:=1) (by decide +kernel)))
private def q108xRead14 : Source := (((Grid.aux5120.dphi.pull 2 0x1b0d8).append 2 (Grid.aux5888.dphi.pull 2 0x2e17)).append 4 (Grid.aux7424.dphi.slice 58 1))
private theorem q108xRead14Ok : q108xRead14.Valid 5 Sample.dphi :=
  (((Grid.certified5120.dphi.short 2 0x1b0d8 (by decide +kernel)).append (Grid.certified5888.dphi.short 2 0x2e17 (by decide +kernel))).append (Grid.certified7424.dphi.slice (i:=58) (m:=1) (by decide +kernel)))
private def q108xRead15 : Source := ((Grid.aux1792.sinc.pull 4 0x572b95cae).append 4 (Grid.aux5120.sinc.slice 203 1))
private theorem q108xRead15Ok : q108xRead15.Valid 5 Sample.sinc :=
  ((Grid.certified1792.sinc.short 4 0x572b95cae (by decide +kernel)).append (Grid.certified5120.sinc.slice (i:=203) (m:=1) (by decide +kernel)))
private def q108xRead16 : Source := (((Grid.aux5120.sinc.pull 2 0x1b0d8).append 2 (Grid.aux5888.sinc.pull 2 0x2e17)).append 4 (Grid.aux7424.sinc.slice 58 1))
private theorem q108xRead16Ok : q108xRead16.Valid 5 Sample.sinc :=
  (((Grid.certified5120.sinc.short 2 0x1b0d8 (by decide +kernel)).append (Grid.certified5888.sinc.short 2 0x2e17 (by decide +kernel))).append (Grid.certified7424.sinc.slice (i:=58) (m:=1) (by decide +kernel)))
private def q108xRead17 : Source := ((Grid.aux1792.th.pull 4 0x572b95cae).append 4 (Grid.aux5120.th.slice 203 1))
private theorem q108xRead17Ok : q108xRead17.Valid 5 Sample.th :=
  ((Grid.certified1792.th.short 4 0x572b95cae (by decide +kernel)).append (Grid.certified5120.th.slice (i:=203) (m:=1) (by decide +kernel)))
private def q108xRead18 : Source := (((Grid.aux5120.th.pull 2 0x1b0d8).append 2 (Grid.aux5888.th.pull 2 0x2e17)).append 4 (Grid.aux7424.th.slice 58 1))
private theorem q108xRead18Ok : q108xRead18.Valid 5 Sample.th :=
  (((Grid.certified5120.th.short 2 0x1b0d8 (by decide +kernel)).append (Grid.certified5888.th.short 2 0x2e17 (by decide +kernel))).append (Grid.certified7424.th.slice (i:=58) (m:=1) (by decide +kernel)))
def q108xInput : Cubes := ⟨⟨⟨0x040001e000000000000000000000000004000420000000000000000000000000040003c0000000000000000000000000040003600000000000000000000000000400030000000000,true⟩,⟨0x040002100000000000000000000000000400048000000000000000000000000004000420000000000000000000000000040003c00000000000000000000000000400036000000000,true⟩⟩,⟨⟨0x0400007ae147ae1400000000000000000400007ae147ae1400000000000000000400007ae147ae1400000000000000000400007ae147ae1400000000000000000400007ae147ae14,true⟩,⟨0x04000099999999990000000000000000040000b851eb851f0000000000000000040000b851eb851f0000000000000000040000b851eb851f0000000000000000040000b851eb851f,true⟩⟩,⟨⟨0x040002b52b55555800000000000000000400010000000000000000000000000004000100000000000000000000000000040001000000000000000000000000000400010000000000,true⟩,⟨0x0400043216aaaab1000000000000000004000201142aaaac000000000000000004000201142aaaac0000000000000000040001cf2d2aaaab0000000000000000040001cf2d2aaaab,true⟩⟩,⟨⟨0x040001000000000000000000000000000400010000000000000000000000000004000100000000000000000000000000040001000000000000000000000000000400010000000000,true⟩,⟨0x04000112aef22fa90000000000000000040001342bbe481c000000000000000004000132e07de0af00000000000000000400011c24a0fa79000000000000000004000119675e8562,true⟩⟩⟩
def q108xContract : ContractData := ⟨⟨q108xRead1,q108xRead2⟩,⟨⟨0x0400004e00000000000000000000000004000053a0000000000000000000000004000053900000000000000000000000040000536000000000000000000000000400005310000000,true⟩,⟨q108xRead3,q108xRead4⟩⟩,⟨⟨0x0400003c7000000000000000000000000400002a00000000000000000000000004000029f0000000000000000000000004000029d000000000000000000000000400002990000000,true⟩,⟨q108xRead5,q108xRead6⟩⟩,⟨0x040001aaaaaaaaac0000000000000000040001638e38e38d0000000000000000040001638e38e38d0000000000000000040001638e38e38d0000000000000000040001638e38e38d,0x040002155555555800000000000000000400021555555558000000000000000004000215555555580000000000000000040002155555555800000000000000000400021555555558⟩,⟨q108xRead7,q108xRead8⟩,⟨⟨q108xRead9,⟨q108xRead10,q108xRead11⟩⟩,⟨q108xRead12,⟨q108xRead13,q108xRead14⟩⟩⟩,⟨q108xRead15,q108xRead16⟩,⟨q108xRead17,q108xRead18⟩,⟨⟨0x0400014726b50f16000000000000000004000100152130960000000000000000040001002cbf61620000000000000000040001005ecd8cf0000000000000000004000100c905cadf,0x04000accaf89ca49000000000000000004000101345035b70000000000000000040001029025b4fd0000000000000000040001041f6cbd2b000000000000000004000108e343687e⟩,⟨0x040000da83bd34b40000000000000000040000c129f6a7e70000000000000000040000bb7ca859a60000000000000000040000b6deeecbe50000000000000000040000ad5a2eb240,0x0400016bb6ae20cc0000000000000000040001301cef352400000000000000000400012d5bce16740000000000000000040001298817081700000000000000000400012389894699⟩,⟨0x04000043478086bb00000000000000000400007fbb1a7eca00000000000000000400007fbb1a7eca00000000000000000400008d7e15b45800000000000000000400008d7e15b458,0x0400005e8ba28d0c00000000000000000400010000000000000000000000000004000100000000000000000000000000040001000000000000000000000000000400010000000000⟩,⟨0x04000000000000000000000000000000040000b909b716b60000000000000000040000b986ab74230000000000000000040000ba15b35acb0000000000000000040000bbc80a4ed9,true⟩,⟨0x0400014b28df8a100000000000000000040000fdda82de1a0000000000000000040000fdda82de1a0000000000000000040000f1315fb0a60000000000000000040000f1315fb0a6,true⟩⟩⟩
theorem q108xContractValid : q108xContract.Valid 5 := ⟨⟨q108xRead1Ok,q108xRead2Ok⟩,⟨q108xRead3Ok,q108xRead4Ok⟩,⟨q108xRead5Ok,q108xRead6Ok⟩,⟨q108xRead7Ok,q108xRead8Ok⟩,⟨⟨q108xRead9Ok,⟨q108xRead10Ok,q108xRead11Ok⟩⟩,⟨q108xRead12Ok,⟨q108xRead13Ok,q108xRead14Ok⟩⟩⟩,⟨q108xRead15Ok,q108xRead16Ok⟩,⟨q108xRead17Ok,q108xRead18Ok⟩⟩
theorem q108xCheck : q108xContract.empty 5 .post q108xInput = true := by decide +kernel
theorem q108xDone  : Solved p13 .post 81 5 q108xInput := q108xContractValid.empty q108xCheck
end FreeOrder.FullInfo.Packed.GenPost13
