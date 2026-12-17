import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.AuxGrid.Page03
import FreeOrder.FullInfo.AuxGrid.Page05
import FreeOrder.FullInfo.AuxGrid.Page06
import FreeOrder.FullInfo.AuxGrid.Page07
import FreeOrder.FullInfo.AuxGrid.Page08
import FreeOrder.FullInfo.AuxGrid.Page09
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.PriceGrid.Page04
import FreeOrder.FullInfo.PriceGrid.Page05
import FreeOrder.FullInfo.PriceGrid.Page06
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q246xRead1 : Source := ((((Grid.page7680.discount.slice 0 1).append 1 (Grid.page9216.discount.slice 0 1)).append 2 ((Grid.page10752.discount.slice 0 1).append 1 (Grid.page7680.discount.pull 2 0x0))).append 5 (Grid.page9216.discount.slice 0 1))
private theorem q246xRead1Ok : q246xRead1.Valid 6 Sample.v :=
  ((((Grid.verified7680.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified9216.1.slice (i:=0) (m:=1) (by decide +kernel))).append ((Grid.verified10752.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified7680.1.pullFull 2 0x0))).append (Grid.verified9216.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q246xRead2 : Source := ((((Grid.page9216.discount.slice 0 1).append 1 (Grid.page10752.discount.slice 0 1)).append 2 ((Grid.page12288.discount.slice 0 1).append 1 (Grid.page9216.discount.pull 2 0x0))).append 5 (Grid.page10752.discount.slice 0 1))
private theorem q246xRead2Ok : q246xRead2.Valid 6 Sample.v :=
  ((((Grid.verified9216.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified10752.1.slice (i:=0) (m:=1) (by decide +kernel))).append ((Grid.verified12288.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified9216.1.pullFull 2 0x0))).append (Grid.verified10752.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q246xRead3 : Source := ((Grid.page1024.discount.pull 4 0x7049a1ee0).append 4 (Grid.page1536.discount.pull 2 0x238df))
private theorem q246xRead3Ok : q246xRead3.Valid 6 Sample.v :=
  ((Grid.verified1024.1.pullFull 4 0x7049a1ee0).append (Grid.verified1536.1.pullFull 2 0x238df))
private def q246xRead4 : Source := ((Grid.page1024.discount.pull 4 0x70c9e20e1).append 4 (Grid.page1536.discount.pull 2 0x23ae0))
private theorem q246xRead4Ok : q246xRead4.Valid 6 Sample.v :=
  ((Grid.verified1024.1.pullFull 4 0x70c9e20e1).append (Grid.verified1536.1.pullFull 2 0x23ae0))
private def q246xRead5 : Source := (Grid.page512.discount.pull 6 0x1025e2f245025e)
private theorem q246xRead5Ok : q246xRead5.Valid 6 Sample.v :=
  (Grid.verified512.1.pullFull 6 0x1025e2f245025e)
private def q246xRead6 : Source := (Grid.page512.discount.pull 6 0x1045f2fa49045f)
private theorem q246xRead6Ok : q246xRead6.Valid 6 Sample.v :=
  (Grid.verified512.1.pullFull 6 0x1045f2fa49045f)
private def q246xRead7 : Source := (((Grid.page2048.discount.slice 164 1).append 1 (Grid.page2560.discount.slice 76 1)).append 2 ((Grid.page4096.discount.slice 76 1).append 1 (Grid.page0.discount.pull 3 0x0)))
private theorem q246xRead7Ok : q246xRead7.Valid 6 Sample.v :=
  (((Grid.verified2048.1.slice (i:=164) (m:=1) (by decide +kernel)).append (Grid.verified2560.1.slice (i:=76) (m:=1) (by decide +kernel))).append ((Grid.verified4096.1.slice (i:=76) (m:=1) (by decide +kernel)).append (Grid.verified0.1.pullFull 3 0x0)))
private def q246xRead8 : Source := ((((Grid.page7168.discount.slice 81 1).append 1 (Grid.page8704.discount.slice 81 1)).append 2 ((Grid.page10240.discount.slice 81 1).append 1 (Grid.page5120.discount.slice 451 1))).append 4 ((Grid.page2560.discount.slice 1 1).append 1 (Grid.page2048.discount.slice 195 1)))
private theorem q246xRead8Ok : q246xRead8.Valid 6 Sample.v :=
  ((((Grid.verified7168.1.slice (i:=81) (m:=1) (by decide +kernel)).append (Grid.verified8704.1.slice (i:=81) (m:=1) (by decide +kernel))).append ((Grid.verified10240.1.slice (i:=81) (m:=1) (by decide +kernel)).append (Grid.verified5120.1.slice (i:=451) (m:=1) (by decide +kernel)))).append ((Grid.verified2560.1.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.verified2048.1.slice (i:=195) (m:=1) (by decide +kernel))))
private def q246xRead9 : Source := (((Grid.aux1792.phi.pull 3 0x2b95cae).append 3 (Grid.aux3584.phi.slice 60 1)).append 4 ((Grid.aux6400.phi.slice 254 1).append 1 (Grid.aux8448.phi.slice 60 1)))
private theorem q246xRead9Ok : q246xRead9.Valid 6 Sample.phi :=
  (((Grid.certified1792.phi.short 3 0x2b95cae (by decide +kernel)).append (Grid.certified3584.phi.slice (i:=60) (m:=1) (by decide +kernel))).append ((Grid.certified6400.phi.slice (i:=254) (m:=1) (by decide +kernel)).append (Grid.certified8448.phi.slice (i:=60) (m:=1) (by decide +kernel))))
private def q246xRead10 : Source := (((Grid.aux1792.dphi.pull 3 0x2b95cae).append 3 (Grid.aux3584.dphi.slice 60 1)).append 4 ((Grid.aux6400.dphi.slice 254 1).append 1 (Grid.aux8448.dphi.slice 60 1)))
private theorem q246xRead10Ok : q246xRead10.Valid 6 Sample.dphi :=
  (((Grid.certified1792.dphi.short 3 0x2b95cae (by decide +kernel)).append (Grid.certified3584.dphi.slice (i:=60) (m:=1) (by decide +kernel))).append ((Grid.certified6400.dphi.slice (i:=254) (m:=1) (by decide +kernel)).append (Grid.certified8448.dphi.slice (i:=60) (m:=1) (by decide +kernel))))
private def q246xRead11 : Source := (((Grid.aux1792.dphi.pull 3 0x2bd5eaf).append 3 (Grid.aux3584.dphi.slice 61 1)).append 4 ((Grid.aux6400.dphi.slice 255 1).append 1 (Grid.aux8448.dphi.slice 61 1)))
private theorem q246xRead11Ok : q246xRead11.Valid 6 Sample.dphi :=
  (((Grid.certified1792.dphi.short 3 0x2bd5eaf (by decide +kernel)).append (Grid.certified3584.dphi.slice (i:=61) (m:=1) (by decide +kernel))).append ((Grid.certified6400.dphi.slice (i:=255) (m:=1) (by decide +kernel)).append (Grid.certified8448.dphi.slice (i:=61) (m:=1) (by decide +kernel))))
private def q246xRead12 : Source := ((((Grid.aux5376.phi.slice 91 1).append 1 (Grid.aux6400.phi.pull 2 0x166b3)).append 3 ((Grid.aux7936.phi.slice 49 1).append 1 (Grid.aux8448.phi.slice 162 1))).append 5 (Grid.aux9984.phi.slice 127 1))
private theorem q246xRead12Ok : q246xRead12.Valid 6 Sample.phi :=
  ((((Grid.certified5376.phi.slice (i:=91) (m:=1) (by decide +kernel)).append (Grid.certified6400.phi.short 2 0x166b3 (by decide +kernel))).append ((Grid.certified7936.phi.slice (i:=49) (m:=1) (by decide +kernel)).append (Grid.certified8448.phi.slice (i:=162) (m:=1) (by decide +kernel)))).append (Grid.certified9984.phi.slice (i:=127) (m:=1) (by decide +kernel)))
private def q246xRead13 : Source := ((((Grid.aux5376.dphi.slice 91 1).append 1 (Grid.aux6400.dphi.pull 2 0x166b3)).append 3 ((Grid.aux7936.dphi.slice 49 1).append 1 (Grid.aux8448.dphi.slice 162 1))).append 5 (Grid.aux9984.dphi.slice 127 1))
private theorem q246xRead13Ok : q246xRead13.Valid 6 Sample.dphi :=
  ((((Grid.certified5376.dphi.slice (i:=91) (m:=1) (by decide +kernel)).append (Grid.certified6400.dphi.short 2 0x166b3 (by decide +kernel))).append ((Grid.certified7936.dphi.slice (i:=49) (m:=1) (by decide +kernel)).append (Grid.certified8448.dphi.slice (i:=162) (m:=1) (by decide +kernel)))).append (Grid.certified9984.dphi.slice (i:=127) (m:=1) (by decide +kernel)))
private def q246xRead14 : Source := ((((Grid.aux5376.dphi.slice 92 1).append 1 (Grid.aux6400.dphi.pull 2 0x168b4)).append 3 ((Grid.aux7936.dphi.slice 50 1).append 1 (Grid.aux8448.dphi.slice 163 1))).append 5 (Grid.aux9984.dphi.slice 128 1))
private theorem q246xRead14Ok : q246xRead14.Valid 6 Sample.dphi :=
  ((((Grid.certified5376.dphi.slice (i:=92) (m:=1) (by decide +kernel)).append (Grid.certified6400.dphi.short 2 0x168b4 (by decide +kernel))).append ((Grid.certified7936.dphi.slice (i:=50) (m:=1) (by decide +kernel)).append (Grid.certified8448.dphi.slice (i:=163) (m:=1) (by decide +kernel)))).append (Grid.certified9984.dphi.slice (i:=128) (m:=1) (by decide +kernel)))
private def q246xRead15 : Source := (((Grid.aux1792.sinc.pull 3 0x2b95cae).append 3 (Grid.aux3584.sinc.slice 60 1)).append 4 ((Grid.aux6400.sinc.slice 254 1).append 1 (Grid.aux8448.sinc.slice 60 1)))
private theorem q246xRead15Ok : q246xRead15.Valid 6 Sample.sinc :=
  (((Grid.certified1792.sinc.short 3 0x2b95cae (by decide +kernel)).append (Grid.certified3584.sinc.slice (i:=60) (m:=1) (by decide +kernel))).append ((Grid.certified6400.sinc.slice (i:=254) (m:=1) (by decide +kernel)).append (Grid.certified8448.sinc.slice (i:=60) (m:=1) (by decide +kernel))))
private def q246xRead16 : Source := ((((Grid.aux5376.sinc.slice 92 1).append 1 (Grid.aux6400.sinc.pull 2 0x168b4)).append 3 ((Grid.aux7936.sinc.slice 50 1).append 1 (Grid.aux8448.sinc.slice 163 1))).append 5 (Grid.aux9984.sinc.slice 128 1))
private theorem q246xRead16Ok : q246xRead16.Valid 6 Sample.sinc :=
  ((((Grid.certified5376.sinc.slice (i:=92) (m:=1) (by decide +kernel)).append (Grid.certified6400.sinc.short 2 0x168b4 (by decide +kernel))).append ((Grid.certified7936.sinc.slice (i:=50) (m:=1) (by decide +kernel)).append (Grid.certified8448.sinc.slice (i:=163) (m:=1) (by decide +kernel)))).append (Grid.certified9984.sinc.slice (i:=128) (m:=1) (by decide +kernel)))
private def q246xRead17 : Source := (((Grid.aux1792.th.pull 3 0x2b95cae).append 3 (Grid.aux3584.th.slice 60 1)).append 4 ((Grid.aux6400.th.slice 254 1).append 1 (Grid.aux8448.th.slice 60 1)))
private theorem q246xRead17Ok : q246xRead17.Valid 6 Sample.th :=
  (((Grid.certified1792.th.short 3 0x2b95cae (by decide +kernel)).append (Grid.certified3584.th.slice (i:=60) (m:=1) (by decide +kernel))).append ((Grid.certified6400.th.slice (i:=254) (m:=1) (by decide +kernel)).append (Grid.certified8448.th.slice (i:=60) (m:=1) (by decide +kernel))))
private def q246xRead18 : Source := ((((Grid.aux5376.th.slice 92 1).append 1 (Grid.aux6400.th.pull 2 0x168b4)).append 3 ((Grid.aux7936.th.slice 50 1).append 1 (Grid.aux8448.th.slice 163 1))).append 5 (Grid.aux9984.th.slice 128 1))
private theorem q246xRead18Ok : q246xRead18.Valid 6 Sample.th :=
  ((((Grid.certified5376.th.slice (i:=92) (m:=1) (by decide +kernel)).append (Grid.certified6400.th.short 2 0x168b4 (by decide +kernel))).append ((Grid.certified7936.th.slice (i:=50) (m:=1) (by decide +kernel)).append (Grid.certified8448.th.slice (i:=163) (m:=1) (by decide +kernel)))).append (Grid.certified9984.th.slice (i:=128) (m:=1) (by decide +kernel)))
def q246xInput : Cubes := ⟨⟨⟨0x04000240000000000000000000000000040001e0000000000000000000000000040001e0000000000000000000000000040002a000000000000000000000000004000240000000000000000000000000040001e000000000,true⟩,⟨0x040002a0000000000000000000000000040002400000000000000000000000000400024000000000000000000000000004000300000000000000000000000000040002a00000000000000000000000000400024000000000,true⟩⟩,⟨⟨0x04000099999999990000000000000000040000999999999900000000000000000400007ae147ae1400000000000000000400007ae147ae1400000000000000000400007ae147ae1400000000000000000400007ae147ae14,true⟩,⟨0x040000b851eb851f0000000000000000040000b851eb851f0000000000000000040000b851eb851f0000000000000000040000b851eb851f0000000000000000040000b851eb851f0000000000000000040000b851eb851f,true⟩⟩,⟨⟨0x0400037644aaaaae0000000000000000040002b52b5555580000000000000000040001da95aaaaac000000000000000004000100000000000000000000000000040001000000000000000000000000000400010000000000,true⟩,⟨0x040005248955555c000000000000000004000461180000060000000000000000040002b52b55555800000000000000000400023b2255555700000000000000000400023b225555570000000000000000040001da95aaaaac,true⟩⟩,⟨⟨0x04000100000000000000000000000000040001000000000000000000000000000400010000000000000000000000000004000100000000000000000000000000040001000000000000000000000000000400010000000000,true⟩,⟨0x040001336edea90600000000000000000400011a36058cc000000000000000000400010c1402e322000000000000000004000140e426accf00000000000000000400013b1795a0da00000000000000000400010c1402e322,true⟩⟩⟩
def q246xContract : ContractData := ⟨⟨q246xRead1,q246xRead2⟩,⟨⟨0x04000071c000000000000000000000000400006df000000000000000000000000400004e0000000000000000000000000400005260000000000000000000000004000050f000000000000000000000000400004e00000000,true⟩,⟨q246xRead3,q246xRead4⟩⟩,⟨⟨0x0400002810000000000000000000000004000025e0000000000000000000000004000025e00000000000000000000000040000291000000000000000000000000400002810000000000000000000000004000025e0000000,true⟩,⟨q246xRead5,q246xRead6⟩⟩,⟨0x040001638e38e38d0000000000000000040001638e38e38d0000000000000000040001638e38e38d0000000000000000040001638e38e38d0000000000000000040001638e38e38d0000000000000000040001638e38e38d,0x040001aaaaaaaaad0000000000000000040001aaaaaaaaad00000000000000000400021555555558000000000000000004000215555555580000000000000000040002155555555800000000000000000400021555555558⟩,⟨q246xRead7,q246xRead8⟩,⟨⟨q246xRead9,⟨q246xRead10,q246xRead11⟩⟩,⟨q246xRead12,⟨q246xRead13,q246xRead14⟩⟩⟩,⟨q246xRead15,q246xRead16⟩,⟨q246xRead17,q246xRead18⟩,⟨⟨0x04000100000000000000000000000000040001000000000000000000000000000400010000000000000000000000000004000101ab072b860000000000000000040001038ea570f4000000000000000004000107a63b6a6a,0x0400010000000000000000000000000004000100000000000000000000000000040001000000000000000000000000000400012660e0aae700000000000000000400016196c768a80000000000000000040001838c9e8ada⟩,⟨0x040000b1c71c71c50000000000000000040000b1c71c71c50000000000000000040000b1c71c71c500000000000000000400009350f96af600000000000000000400007e2b906d9c0000000000000000040000770afb19dc,0x0400010e58f95559000000000000000004000115f2dbbb1d0000000000000000040001a86b231cff0000000000000000040001165d4d86170000000000000000040001026d6cd1de0000000000000000040000f177e6edfe⟩,⟨0x0400003e394fdf05000000000000000004000049124db5b600000000000000000400005e8ba28d0b000000000000000004000072bf43dae4000000000000000004000072bf43dae400000000000000000400008a175e284c,0x04000049f22dc2ab00000000000000000400005e8ba28d0c00000000000000000400008a175e284d000000000000000004000100000000000000000000000000040001000000000000000000000000000400010000000000⟩,⟨0x040000000000000000000000000000000400000000000000000000000000000004000000000000000000000000000000040000c5f56eed710000000000000000040000d8f4a7231a0000000000000000040000e322b3fa15,true⟩,⟨0x0400013da66400a9000000000000000004000133ea63bf140000000000000000040001209f28270000000000000000000400010bd4a5cb6b00000000000000000400010bd4a5cb6b0000000000000000040000f425275d0b,true⟩⟩⟩
theorem q246xContractValid : q246xContract.Valid 6 := ⟨⟨q246xRead1Ok,q246xRead2Ok⟩,⟨q246xRead3Ok,q246xRead4Ok⟩,⟨q246xRead5Ok,q246xRead6Ok⟩,⟨q246xRead7Ok,q246xRead8Ok⟩,⟨⟨q246xRead9Ok,⟨q246xRead10Ok,q246xRead11Ok⟩⟩,⟨q246xRead12Ok,⟨q246xRead13Ok,q246xRead14Ok⟩⟩⟩,⟨q246xRead15Ok,q246xRead16Ok⟩,⟨q246xRead17Ok,q246xRead18Ok⟩⟩
theorem q246xCheck : q246xContract.empty 6 .post q246xInput = true := by decide +kernel
theorem q246xDone  : Solved p13 .post 82 6 q246xInput := q246xContractValid.empty q246xCheck
end FreeOrder.FullInfo.Packed.GenPost13
