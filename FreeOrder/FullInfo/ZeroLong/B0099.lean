import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.AuxGrid.Page36
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.HighGrid.Tile49152
import FreeOrder.FullInfo.HighGrid.Tile62976
import FreeOrder.FullInfo.HighGrid.Tile73728
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page05
import FreeOrder.FullInfo.PriceGrid.Page08
import FreeOrder.FullInfo.PriceGrid.Page11
import FreeOrder.FullInfo.PriceGrid.Page29
import FreeOrder.FullInfo.PriceGrid.Page33
import FreeOrder.FullInfo.PriceGrid.Page36
import FreeOrder.FullInfo.PriceGrid.Page45
import FreeOrder.FullInfo.PriceGrid.Page47
import FreeOrder.FullInfo.PriceGrid.Page48
import FreeOrder.FullInfo.MiddleZero
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenZeroLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q99xRead1 : Source := ((Grid.page92160.discount.pull 3 0x0).append 3 (Grid.page67584.discount.pull 3 0x0))
private theorem q99xRead1Ok : q99xRead1.Valid 6 Sample.v :=
  ((Grid.verified92160.1.pullFull 3 0x0).append (Grid.verified67584.1.pullFull 3 0x0))
private def q99xRead2 : Source := ((Grid.page98304.discount.pull 3 0x0).append 3 (Grid.page73728.discount.pull 3 0x0))
private theorem q99xRead2Ok : q99xRead2.Valid 6 Sample.v :=
  ((Grid.verified98304.1.pullFull 3 0x0).append (Grid.verified73728.1.pullFull 3 0x0))
private def q99xRead3 : Source := (Grid.page0.discount.pull 6 0x804040200806)
private theorem q99xRead3Ok : q99xRead3.Valid 6 Sample.v :=
  (Grid.verified0.1.pullFull 6 0x804040200806)
private def q99xRead4 : Source := (Grid.page0.discount.pull 6 0xa05048240a07)
private theorem q99xRead4Ok : q99xRead4.Valid 6 Sample.v :=
  (Grid.verified0.1.pullFull 6 0xa05048240a07)
private def q99xRead5 : Source := (((Grid.page11264.discount.slice 43 1).append 1 (Grid.page11776.discount.slice 121 1)).append 2 (Grid.page10240.discount.pull 4 0x76bb5daed))
private theorem q99xRead5Ok : q99xRead5.Valid 6 Sample.v :=
  (((Grid.verified11264.1.slice (i:=43) (m:=1) (by decide +kernel)).append (Grid.verified11776.1.slice (i:=121) (m:=1) (by decide +kernel))).append (Grid.verified10240.1.pullFull 4 0x76bb5daed))
private def q99xRead6 : Source := (((Grid.page11264.discount.slice 44 1).append 1 (Grid.page11776.discount.slice 122 1)).append 2 (Grid.page10240.discount.pull 4 0x773b9dcee))
private theorem q99xRead6Ok : q99xRead6.Valid 6 Sample.v :=
  (((Grid.verified11264.1.slice (i:=44) (m:=1) (by decide +kernel)).append (Grid.verified11776.1.slice (i:=122) (m:=1) (by decide +kernel))).append (Grid.verified10240.1.pullFull 4 0x773b9dcee))
private def q99xRead7 : Source := ((Grid.page17920.discount.pull 3 0x7b7f3f5).append 3 (Grid.page4096.discount.pull 3 0x3b5daed))
private theorem q99xRead7Ok : q99xRead7.Valid 6 Sample.v :=
  ((Grid.verified17920.1.pullFull 3 0x7b7f3f5).append (Grid.verified4096.1.pullFull 3 0x3b5daed))
private def q99xRead8 : Source := (((Grid.page60928.discount.slice 502 1).append 1 (Grid.page97792.discount.pull 2 0x3dff7)).append 3 (Grid.page24064.discount.pull 3 0x7eff7f3))
private theorem q99xRead8Ok : q99xRead8.Valid 6 Sample.v :=
  (((Grid.verified60928.1.slice (i:=502) (m:=1) (by decide +kernel)).append (Grid.verified97792.1.pullFull 2 0x3dff7)).append (Grid.verified24064.1.pullFull 3 0x7eff7f3))
private def q99xRead9 : Source := (((Grid.aux36864.phi.slice 9 1).append 1 (Grid.aux0.phi.pull 2 0x2008)).append 3 (Grid.aux49152.phi.pull 3 0x10080c))
private theorem q99xRead9Ok : q99xRead9.Valid 6 Sample.phi :=
  (((Grid.certified36864.phi.slice (i:=9) (m:=1) (by decide +kernel)).append (Grid.certified0.phi.short 2 0x2008 (by decide +kernel))).append (Grid.certified49152.phi.short 3 0x10080c (by decide +kernel)))
private def q99xRead10 : Source := (((Grid.aux36864.dphi.slice 9 1).append 1 (Grid.aux0.dphi.pull 2 0x2008)).append 3 (Grid.aux49152.dphi.pull 3 0x10080c))
private theorem q99xRead10Ok : q99xRead10.Valid 6 Sample.dphi :=
  (((Grid.certified36864.dphi.slice (i:=9) (m:=1) (by decide +kernel)).append (Grid.certified0.dphi.short 2 0x2008 (by decide +kernel))).append (Grid.certified49152.dphi.short 3 0x10080c (by decide +kernel)))
private def q99xRead11 : Source := (((Grid.aux36864.dphi.slice 10 1).append 1 (Grid.aux0.dphi.pull 2 0x2209)).append 3 (Grid.aux49152.dphi.pull 3 0x140a0d))
private theorem q99xRead11Ok : q99xRead11.Valid 6 Sample.dphi :=
  (((Grid.certified36864.dphi.slice (i:=10) (m:=1) (by decide +kernel)).append (Grid.certified0.dphi.short 2 0x2209 (by decide +kernel))).append (Grid.certified49152.dphi.short 3 0x140a0d (by decide +kernel)))
private def q99xRead12 : Source := ((Grid.aux73728.phi.pull 3 0x480c0a).append 3 (Grid.aux63232.phi.pull 3 0x4c2613))
private theorem q99xRead12Ok : q99xRead12.Valid 6 Sample.phi :=
  ((Grid.certified73728.phi.short 3 0x480c0a (by decide +kernel)).append (Grid.certified63232.phi.short 3 0x4c2613 (by decide +kernel)))
private def q99xRead13 : Source := ((Grid.aux73728.dphi.pull 3 0x480c0a).append 3 (Grid.aux63232.dphi.pull 3 0x4c2613))
private theorem q99xRead13Ok : q99xRead13.Valid 6 Sample.dphi :=
  ((Grid.certified73728.dphi.short 3 0x480c0a (by decide +kernel)).append (Grid.certified63232.dphi.short 3 0x4c2613 (by decide +kernel)))
private def q99xRead14 : Source := ((Grid.aux73728.dphi.pull 3 0x4c0e0b).append 3 (Grid.aux63232.dphi.pull 3 0x502814))
private theorem q99xRead14Ok : q99xRead14.Valid 6 Sample.dphi :=
  ((Grid.certified73728.dphi.short 3 0x4c0e0b (by decide +kernel)).append (Grid.certified63232.dphi.short 3 0x502814 (by decide +kernel)))
private def q99xRead15 : Source := (((Grid.aux36864.sinc.slice 9 1).append 1 (Grid.aux0.sinc.pull 2 0x2008)).append 3 (Grid.aux49152.sinc.pull 3 0x10080c))
private theorem q99xRead15Ok : q99xRead15.Valid 6 Sample.sinc :=
  (((Grid.certified36864.sinc.slice (i:=9) (m:=1) (by decide +kernel)).append (Grid.certified0.sinc.short 2 0x2008 (by decide +kernel))).append (Grid.certified49152.sinc.short 3 0x10080c (by decide +kernel)))
private def q99xRead16 : Source := ((Grid.aux73728.sinc.pull 3 0x4c0e0b).append 3 (Grid.aux63232.sinc.pull 3 0x502814))
private theorem q99xRead16Ok : q99xRead16.Valid 6 Sample.sinc :=
  ((Grid.certified73728.sinc.short 3 0x4c0e0b (by decide +kernel)).append (Grid.certified63232.sinc.short 3 0x502814 (by decide +kernel)))
private def q99xRead17 : Source := (((Grid.aux36864.th.slice 9 1).append 1 (Grid.aux0.th.pull 2 0x2008)).append 3 (Grid.aux49152.th.pull 3 0x10080c))
private theorem q99xRead17Ok : q99xRead17.Valid 6 Sample.th :=
  (((Grid.certified36864.th.slice (i:=9) (m:=1) (by decide +kernel)).append (Grid.certified0.th.short 2 0x2008 (by decide +kernel))).append (Grid.certified49152.th.short 3 0x10080c (by decide +kernel)))
private def q99xRead18 : Source := ((Grid.aux73728.th.pull 3 0x4c0e0b).append 3 (Grid.aux63232.th.pull 3 0x502814))
private theorem q99xRead18Ok : q99xRead18.Valid 6 Sample.th :=
  ((Grid.certified73728.th.short 3 0x4c0e0b (by decide +kernel)).append (Grid.certified63232.th.short 3 0x502814 (by decide +kernel)))
def q99xInput : Cubes := ⟨⟨⟨packedWord(6,43,288248518093570048,0x180000000003000000000060000000000),true⟩,⟨packedWord(6,43,288250167361011712,0x180000000003000000000060000000000),true⟩⟩,⟨⟨packedWord(6,32,288230378350734999,0x83126e9883126e98000000004189374c),true⟩,⟨packedWord(6,32,288230379450246627,0xc49ba5e4c49ba5e4c49ba5e4c49ba5e4000000004189374c),true⟩⟩,⟨⟨packedWord(6,53,288231475663339520,0x2edf000000000176f80000000005dbe000000000000000000000000000000000000bb7c000000000),true⟩,⟨packedWord(6,54,291529735668760576,0x8c9d000000000232740000000002edf000000000000000000000002edf00000000005dbe000000000),true⟩⟩,⟨⟨packedWord(6,40,288230376151711744,0x800000000000000000000000000000000000000000000000000000000000),true⟩,⟨packedWord(6,40,288230651029618688,0xc00000000040000000004000000000000000000000000000000000000000),true⟩⟩⟩
def q99xContract : ContractData := ⟨⟨q99xRead1,q99xRead2⟩,⟨⟨packedWord(6,31,288230377225453568,0x8000000100000000000000020000000),true⟩,⟨q99xRead3,q99xRead4⟩⟩,⟨⟨packedWord(6,39,288233188549984256,0x2c6000000033e0000000),true⟩,⟨q99xRead5,q99xRead6⟩⟩,⟨packedWord(6,48,288413628089664855,0xa6aaaaab5e5a53555555940d),packedWord(6,48,288505254058662245,0xfa00000201acfa00000201ac000000000000000000000000fa00000201ac53555555ca4d)⟩,⟨q99xRead7,q99xRead8⟩,⟨⟨q99xRead9,⟨q99xRead10,q99xRead11⟩⟩,⟨q99xRead12,⟨q99xRead13,q99xRead14⟩⟩⟩,⟨q99xRead15,q99xRead16⟩,⟨q99xRead17,q99xRead18⟩,⟨⟨packedWord(6,23,288231475663339520,0x33a516e74a2dcf685200000000000000000),packedWord(6,38,288231475799454584,0x8c3b7315ce30edcc5738c3b7315cc0000c802f0000000000000042898)⟩,⟨packedWord(6,47,288321078916485186,0x149c265afcefa9384cb5f9df5270996bf3be00000000000293550069d5ba937f44db8cf),packedWord(6,49,288367948540782070,0x2eb483dbbc70d75a41edde3863e211ae034a48000000000000f9fdf795265e29aa4f8c2099)⟩,⟨packedWord(6,28,288230376294115804,0x87ce9ddd5a181426f0e60612d6c6),packedWord(6,40,288230376334948413,0xaeb09b4fff51407c3fff51407c3000aeb09b4)⟩,⟨packedWord(6,40,288230376151711744,0xff80de8c54ffc27bca9affa1ae3bde),true⟩,⟨packedWord(6,46,288250094805566260,0x1db8e86c527c76e3a1b149f0000000000014ccf6a87bac935cb0ccd36446c389e2626),true⟩⟩⟩
theorem q99xContractValid : q99xContract.Valid 6 := ⟨⟨q99xRead1Ok,q99xRead2Ok⟩,⟨q99xRead3Ok,q99xRead4Ok⟩,⟨q99xRead5Ok,q99xRead6Ok⟩,⟨q99xRead7Ok,q99xRead8Ok⟩,⟨⟨q99xRead9Ok,⟨q99xRead10Ok,q99xRead11Ok⟩⟩,⟨q99xRead12Ok,⟨q99xRead13Ok,q99xRead14Ok⟩⟩⟩,⟨q99xRead15Ok,q99xRead16Ok⟩,⟨q99xRead17Ok,q99xRead18Ok⟩⟩
theorem q99xCheck : Wide.empty q99xContract 6 .long q99xInput = true := by decide +kernel
theorem q99xDone  : Solved pMiddleZero .long 1 6 q99xInput := Wide.empty_correct q99xContractValid q99xCheck
end FreeOrder.FullInfo.Packed.GenZeroLong
