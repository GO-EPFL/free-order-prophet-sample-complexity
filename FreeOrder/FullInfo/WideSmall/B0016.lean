import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.WidePanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.BatchLinks
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenWideSmall
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q16xRead1 : Source := (((Grid.page512.discount.pull 3 0x4020100).append 3 (Grid.page0.discount.pull 2 0x0)).append 5 (Grid.page512.discount.slice 256 1))
private theorem q16xRead1Ok : q16xRead1.Valid 6 Sample.v :=
  (((Grid.verified512.1.pullFull 3 0x4020100).append (Grid.verified0.1.pullFull 2 0x0)).append (Grid.verified512.1.slice (i:=256) (m:=1) (by decide +kernel)))
private def q16xRead2 : Source := (((Grid.page1024.discount.pull 3 0x2010080).append 3 (Grid.page512.discount.pull 2 0x20100)).append 5 (Grid.page1024.discount.slice 128 1))
private theorem q16xRead2Ok : q16xRead2.Valid 6 Sample.v :=
  (((Grid.verified1024.1.pullFull 3 0x2010080).append (Grid.verified512.1.pullFull 2 0x20100)).append (Grid.verified1024.1.slice (i:=128) (m:=1) (by decide +kernel)))
private def q16xRead3 : Source := (Grid.page0.discount.pull 6 0x0)
private theorem q16xRead3Ok : q16xRead3.Valid 6 Sample.v :=
  (Grid.verified0.1.pullFull 6 0x0)
private def q16xRead4 : Source := (Grid.page0.discount.pull 6 0x201008040201)
private theorem q16xRead4Ok : q16xRead4.Valid 6 Sample.v :=
  (Grid.verified0.1.pullFull 6 0x201008040201)
private def q16xRead5 : Source := (Grid.page0.discount.pull 6 0xb259)
private theorem q16xRead5Ok : q16xRead5.Valid 6 Sample.v :=
  (Grid.verified0.1.pullFull 6 0xb259)
private def q16xRead6 : Source := (Grid.page0.discount.pull 6 0x20100804b45a)
private theorem q16xRead6Ok : q16xRead6.Valid 6 Sample.v :=
  (Grid.verified0.1.pullFull 6 0x20100804b45a)
private def q16xRead7 : Source := (Grid.page0.discount.pull 6 0xd64c4cae367e6)
private theorem q16xRead7Ok : q16xRead7.Valid 6 Sample.v :=
  (Grid.verified0.1.pullFull 6 0xd64c4cae367e6)
private def q16xRead8 : Source := (((Grid.aux512.phi.pull 2 0x19899).append 2 (Grid.aux768.phi.slice 199 1)).append 3 ((Grid.aux512.phi.pull 2 0x16666).append 2 (Grid.aux1024.phi.slice 20 1)))
private theorem q16xRead8Ok : q16xRead8.Valid 6 Sample.phi :=
  (((Grid.certified512.phi.short 2 0x19899 (by decide +kernel)).append (Grid.certified768.phi.slice (i:=199) (m:=1) (by decide +kernel))).append ((Grid.certified512.phi.short 2 0x16666 (by decide +kernel)).append (Grid.certified1024.phi.slice (i:=20) (m:=1) (by decide +kernel))))
private def q16xRead9 : Source := (((Grid.aux512.dphi.pull 2 0x19899).append 2 (Grid.aux768.dphi.slice 199 1)).append 3 ((Grid.aux512.dphi.pull 2 0x16666).append 2 (Grid.aux1024.dphi.slice 20 1)))
private theorem q16xRead9Ok : q16xRead9.Valid 6 Sample.dphi :=
  (((Grid.certified512.dphi.short 2 0x19899 (by decide +kernel)).append (Grid.certified768.dphi.slice (i:=199) (m:=1) (by decide +kernel))).append ((Grid.certified512.dphi.short 2 0x16666 (by decide +kernel)).append (Grid.certified1024.dphi.slice (i:=20) (m:=1) (by decide +kernel))))
private def q16xRead10 : Source := (((Grid.aux512.dphi.pull 2 0x19a9a).append 2 (Grid.aux768.dphi.slice 200 1)).append 3 ((Grid.aux512.dphi.pull 2 0x16867).append 2 (Grid.aux1024.dphi.slice 21 1)))
private theorem q16xRead10Ok : q16xRead10.Valid 6 Sample.dphi :=
  (((Grid.certified512.dphi.short 2 0x19a9a (by decide +kernel)).append (Grid.certified768.dphi.slice (i:=200) (m:=1) (by decide +kernel))).append ((Grid.certified512.dphi.short 2 0x16867 (by decide +kernel)).append (Grid.certified1024.dphi.slice (i:=21) (m:=1) (by decide +kernel))))
private def q16xRead11 : Source := (((Grid.aux768.phi.slice 199 1).append 1 (Grid.aux1024.phi.pull 2 0x10027)).append 3 ((Grid.aux768.phi.pull 2 0x0).append 2 (Grid.aux1024.phi.slice 128 1)))
private theorem q16xRead11Ok : q16xRead11.Valid 6 Sample.phi :=
  (((Grid.certified768.phi.slice (i:=199) (m:=1) (by decide +kernel)).append (Grid.certified1024.phi.short 2 0x10027 (by decide +kernel))).append ((Grid.certified768.phi.short 2 0x0 (by decide +kernel)).append (Grid.certified1024.phi.slice (i:=128) (m:=1) (by decide +kernel))))
private def q16xRead12 : Source := (((Grid.aux768.dphi.slice 199 1).append 1 (Grid.aux1024.dphi.pull 2 0x10027)).append 3 ((Grid.aux768.dphi.pull 2 0x0).append 2 (Grid.aux1024.dphi.slice 128 1)))
private theorem q16xRead12Ok : q16xRead12.Valid 6 Sample.dphi :=
  (((Grid.certified768.dphi.slice (i:=199) (m:=1) (by decide +kernel)).append (Grid.certified1024.dphi.short 2 0x10027 (by decide +kernel))).append ((Grid.certified768.dphi.short 2 0x0 (by decide +kernel)).append (Grid.certified1024.dphi.slice (i:=128) (m:=1) (by decide +kernel))))
private def q16xRead13 : Source := (((Grid.aux768.dphi.slice 200 1).append 1 (Grid.aux1024.dphi.pull 2 0x10228)).append 3 ((Grid.aux768.dphi.pull 2 0x201).append 2 (Grid.aux1024.dphi.slice 129 1)))
private theorem q16xRead13Ok : q16xRead13.Valid 6 Sample.dphi :=
  (((Grid.certified768.dphi.slice (i:=200) (m:=1) (by decide +kernel)).append (Grid.certified1024.dphi.short 2 0x10228 (by decide +kernel))).append ((Grid.certified768.dphi.short 2 0x201 (by decide +kernel)).append (Grid.certified1024.dphi.slice (i:=129) (m:=1) (by decide +kernel))))
private def q16xRead14 : Source := (((Grid.aux512.sinc.pull 2 0x19899).append 2 (Grid.aux768.sinc.slice 199 1)).append 3 ((Grid.aux512.sinc.pull 2 0x16666).append 2 (Grid.aux1024.sinc.slice 20 1)))
private theorem q16xRead14Ok : q16xRead14.Valid 6 Sample.sinc :=
  (((Grid.certified512.sinc.short 2 0x19899 (by decide +kernel)).append (Grid.certified768.sinc.slice (i:=199) (m:=1) (by decide +kernel))).append ((Grid.certified512.sinc.short 2 0x16666 (by decide +kernel)).append (Grid.certified1024.sinc.slice (i:=20) (m:=1) (by decide +kernel))))
private def q16xRead15 : Source := (((Grid.aux768.sinc.slice 200 1).append 1 (Grid.aux1024.sinc.pull 2 0x10228)).append 3 ((Grid.aux768.sinc.pull 2 0x201).append 2 (Grid.aux1024.sinc.slice 129 1)))
private theorem q16xRead15Ok : q16xRead15.Valid 6 Sample.sinc :=
  (((Grid.certified768.sinc.slice (i:=200) (m:=1) (by decide +kernel)).append (Grid.certified1024.sinc.short 2 0x10228 (by decide +kernel))).append ((Grid.certified768.sinc.short 2 0x201 (by decide +kernel)).append (Grid.certified1024.sinc.slice (i:=129) (m:=1) (by decide +kernel))))
private def q16xRead16 : Source := (((Grid.aux512.th.pull 2 0x19899).append 2 (Grid.aux768.th.slice 199 1)).append 3 ((Grid.aux512.th.pull 2 0x16666).append 2 (Grid.aux1024.th.slice 20 1)))
private theorem q16xRead16Ok : q16xRead16.Valid 6 Sample.th :=
  (((Grid.certified512.th.short 2 0x19899 (by decide +kernel)).append (Grid.certified768.th.slice (i:=199) (m:=1) (by decide +kernel))).append ((Grid.certified512.th.short 2 0x16666 (by decide +kernel)).append (Grid.certified1024.th.slice (i:=20) (m:=1) (by decide +kernel))))
private def q16xRead17 : Source := (((Grid.aux768.th.slice 200 1).append 1 (Grid.aux1024.th.pull 2 0x10228)).append 3 ((Grid.aux768.th.pull 2 0x201).append 2 (Grid.aux1024.th.slice 129 1)))
private theorem q16xRead17Ok : q16xRead17.Valid 6 Sample.th :=
  (((Grid.certified768.th.slice (i:=200) (m:=1) (by decide +kernel)).append (Grid.certified1024.th.short 2 0x10228 (by decide +kernel))).append ((Grid.certified768.th.short 2 0x201 (by decide +kernel)).append (Grid.certified1024.th.slice (i:=129) (m:=1) (by decide +kernel))))
def q16xInput : Cubes := ⟨⟨⟨packedWord(6,38,288230376151711744,0xc0000000000000000000000000003000000000c000000003000000000),true⟩,⟨packedWord(6,37,288230582310141952,0x30000000000000000000000000006000000003000000001800000000),true⟩⟩,⟨⟨packedWord(6,38,288230596054037299,0x8f5c28f5c400000000000000000011eb851eb80000000000000000000),true⟩,⟨packedWord(6,38,288230673019851243,0xd70a3d70a800000000000000000011eb851eb90000000000000000000),true⟩⟩,⟨⟨packedWord(6,38,288231200785432576,0x180000000100000000020000000008000000001000000000),true⟩,⟨packedWord(6,38,288231303864647681,0x1ffffffffd80000000100000000027ffffffff9ffffffffc7ffffffff),true⟩⟩,⟨⟨packedWord(6,36,288230441630949968,0x938eec13417f9803bf17f9803bf746b3f956116a5d157000000000),true⟩,⟨packedWord(6,37,288230467398675485,0x37f178d6e400000000000000000024d6cd5f052d9c59208b1363e406),true⟩⟩⟩
def q16xContract : ContractData := ⟨⟨q16xRead1,q16xRead2⟩,⟨⟨packedWord(6,0,288230376151711744,0x0),true⟩,⟨q16xRead3,q16xRead4⟩⟩,⟨⟨packedWord(6,35,288230376151711744,0x2c8000000590000000),true⟩,⟨q16xRead5,q16xRead6⟩⟩,⟨packedWord(6,41,288232666800936275,0x19ed097b42fcf684bda17b6e6e6e6e733da12f685f9ed097b42f),packedWord(6,42,288233610009440496,0x20f0f0f0f1683c3c3c3c58c334fc189383c3c3c3c5a0f0f0f0f16)⟩,⟨q16xRead3,q16xRead7⟩,⟨⟨q16xRead8,⟨q16xRead9,q16xRead10⟩⟩,⟨q16xRead11,⟨q16xRead12,q16xRead13⟩⟩⟩,⟨q16xRead14,q16xRead15⟩,⟨q16xRead16,q16xRead17⟩,⟨⟨packedWord(6,0,288231475663339520,0x0),packedWord(6,0,288231475663339520,0x0)⟩,⟨packedWord(6,40,288231521476324008,0xcf684bda15cf684bda156dcdcdcdcdcf684bda15cf684bda15),packedWord(6,41,288232014301555594,0x108969df694874b2694e699d4f518186491cf68a67288b3ecf82)⟩,⟨packedWord(6,38,288231475663339520,0xd5e6f8091911111110ebda12f68440000000000000000002492492492),packedWord(6,38,288231632736429203,0xc30c30c30cad602b57fc30c30c30c0000000000000000001681681681)⟩,⟨packedWord(6,0,288230376151711744,0x0),true⟩,⟨packedWord(6,37,288231081364999267,0xade5b38400f68e05bec19f446862130353a644f27e3d3d),true⟩⟩⟩
theorem q16xContractValid : q16xContract.Valid 6 := ⟨⟨q16xRead1Ok,q16xRead2Ok⟩,⟨q16xRead3Ok,q16xRead4Ok⟩,⟨q16xRead5Ok,q16xRead6Ok⟩,⟨q16xRead3Ok,q16xRead7Ok⟩,⟨⟨q16xRead8Ok,⟨q16xRead9Ok,q16xRead10Ok⟩⟩,⟨q16xRead11Ok,⟨q16xRead12Ok,q16xRead13Ok⟩⟩⟩,⟨q16xRead14Ok,q16xRead15Ok⟩,⟨q16xRead16Ok,q16xRead17Ok⟩⟩
theorem q16xCheck : Quick.ContractData.empty q16xContract 6 .small q16xInput = true := by decide +kernel
theorem q16xDone  : Solved pWide .small 1 6 q16xInput := Quick.empty q16xContractValid q16xCheck
end FreeOrder.FullInfo.Packed.GenWideSmall
