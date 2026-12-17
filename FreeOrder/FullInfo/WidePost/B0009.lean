import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.AuxGrid.Page02
import FreeOrder.FullInfo.AuxGrid.Page03
import FreeOrder.FullInfo.AuxGrid.Page04
import FreeOrder.FullInfo.AuxGrid.Page06
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.WidePanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.BatchLinks
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenWidePost
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q9xRead1 : Source := (((Grid.page4608.discount.pull 2 0x0).append 2 (Grid.page6144.discount.slice 0 1)).append 3 ((Grid.page3072.discount.pull 2 0x0).append 2 (Grid.page0.discount.slice 0 1)))
private theorem q9xRead1Ok : q9xRead1.Valid 6 Sample.v :=
  (((Grid.verified4608.1.pullFull 2 0x0).append (Grid.verified6144.1.slice (i:=0) (m:=1) (by decide +kernel))).append ((Grid.verified3072.1.pullFull 2 0x0).append (Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel))))
private def q9xRead2 : Source := ((((Grid.page6144.discount.pull 2 0x0).append 2 (Grid.page7680.discount.slice 0 1)).append 3 ((Grid.page4608.discount.slice 0 1).append 1 (Grid.page6144.discount.slice 0 1))).append 5 (Grid.page3072.discount.slice 0 1))
private theorem q9xRead2Ok : q9xRead2.Valid 6 Sample.v :=
  ((((Grid.verified6144.1.pullFull 2 0x0).append (Grid.verified7680.1.slice (i:=0) (m:=1) (by decide +kernel))).append ((Grid.verified4608.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified6144.1.slice (i:=0) (m:=1) (by decide +kernel)))).append (Grid.verified3072.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q9xRead3 : Source := ((Grid.page512.discount.pull 3 0x2f84623).append 3 (Grid.page0.discount.pull 3 0xfe))
private theorem q9xRead3Ok : q9xRead3.Valid 6 Sample.v :=
  ((Grid.verified512.1.pullFull 3 0x2f84623).append (Grid.verified0.1.pullFull 3 0xfe))
private def q9xRead4 : Source := ((Grid.page512.discount.pull 3 0x2fc4824).append 3 (Grid.page0.discount.pull 3 0x402ff))
private theorem q9xRead4Ok : q9xRead4.Valid 6 Sample.v :=
  ((Grid.verified512.1.pullFull 3 0x2fc4824).append (Grid.verified0.1.pullFull 3 0x402ff))
private def q9xRead5 : Source := (((Grid.page1024.discount.pull 3 0x4549048).append 3 (Grid.page512.discount.slice 209 1)).append 4 ((Grid.page1024.discount.slice 152 1).append 1 (Grid.page0.discount.slice 0 1)))
private theorem q9xRead5Ok : q9xRead5.Valid 6 Sample.v :=
  (((Grid.verified1024.1.pullFull 3 0x4549048).append (Grid.verified512.1.slice (i:=209) (m:=1) (by decide +kernel))).append ((Grid.verified1024.1.slice (i:=152) (m:=1) (by decide +kernel)).append (Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel))))
private def q9xRead6 : Source := (((Grid.page1024.discount.pull 3 0x4589249).append 3 (Grid.page512.discount.slice 210 1)).append 4 ((Grid.page1024.discount.slice 153 1).append 1 (Grid.page0.discount.slice 1 1)))
private theorem q9xRead6Ok : q9xRead6.Valid 6 Sample.v :=
  (((Grid.verified1024.1.pullFull 3 0x4589249).append (Grid.verified512.1.slice (i:=210) (m:=1) (by decide +kernel))).append ((Grid.verified1024.1.slice (i:=153) (m:=1) (by decide +kernel)).append (Grid.verified0.1.slice (i:=1) (m:=1) (by decide +kernel))))
private def q9xRead7 : Source := (Grid.page0.discount.pull 6 0x3d)
private theorem q9xRead7Ok : q9xRead7.Valid 6 Sample.v :=
  (Grid.verified0.1.pullFull 6 0x3d)
private def q9xRead8 : Source := (((Grid.page4608.discount.slice 143 1).append 1 (Grid.page2560.discount.pull 2 0x3a56b)).append 3 ((Grid.page3072.discount.pull 2 0x1648f).append 2 (Grid.page2048.discount.slice 204 1)))
private theorem q9xRead8Ok : q9xRead8.Valid 6 Sample.v :=
  (((Grid.verified4608.1.slice (i:=143) (m:=1) (by decide +kernel)).append (Grid.verified2560.1.pullFull 2 0x3a56b)).append ((Grid.verified3072.1.pullFull 2 0x1648f).append (Grid.verified2048.1.slice (i:=204) (m:=1) (by decide +kernel))))
private def q9xRead9 : Source := ((((Grid.aux1280.phi.slice 112 1).append 1 (Grid.aux3072.phi.slice 148 1)).append 2 ((Grid.aux4608.phi.slice 45 1).append 1 (Grid.aux1280.phi.slice 112 1))).append 4 ((Grid.aux2816.phi.slice 77 1).append 1 (Grid.aux768.phi.slice 51 1)))
private theorem q9xRead9Ok : q9xRead9.Valid 6 Sample.phi :=
  ((((Grid.certified1280.phi.slice (i:=112) (m:=1) (by decide +kernel)).append (Grid.certified3072.phi.slice (i:=148) (m:=1) (by decide +kernel))).append ((Grid.certified4608.phi.slice (i:=45) (m:=1) (by decide +kernel)).append (Grid.certified1280.phi.slice (i:=112) (m:=1) (by decide +kernel)))).append ((Grid.certified2816.phi.slice (i:=77) (m:=1) (by decide +kernel)).append (Grid.certified768.phi.slice (i:=51) (m:=1) (by decide +kernel))))
private def q9xRead10 : Source := ((((Grid.aux1280.dphi.slice 112 1).append 1 (Grid.aux3072.dphi.slice 148 1)).append 2 ((Grid.aux4608.dphi.slice 45 1).append 1 (Grid.aux1280.dphi.slice 112 1))).append 4 ((Grid.aux2816.dphi.slice 77 1).append 1 (Grid.aux768.dphi.slice 51 1)))
private theorem q9xRead10Ok : q9xRead10.Valid 6 Sample.dphi :=
  ((((Grid.certified1280.dphi.slice (i:=112) (m:=1) (by decide +kernel)).append (Grid.certified3072.dphi.slice (i:=148) (m:=1) (by decide +kernel))).append ((Grid.certified4608.dphi.slice (i:=45) (m:=1) (by decide +kernel)).append (Grid.certified1280.dphi.slice (i:=112) (m:=1) (by decide +kernel)))).append ((Grid.certified2816.dphi.slice (i:=77) (m:=1) (by decide +kernel)).append (Grid.certified768.dphi.slice (i:=51) (m:=1) (by decide +kernel))))
private def q9xRead11 : Source := ((((Grid.aux1280.dphi.slice 113 1).append 1 (Grid.aux3072.dphi.slice 149 1)).append 2 ((Grid.aux4608.dphi.slice 46 1).append 1 (Grid.aux1280.dphi.slice 113 1))).append 4 ((Grid.aux2816.dphi.slice 78 1).append 1 (Grid.aux768.dphi.slice 52 1)))
private theorem q9xRead11Ok : q9xRead11.Valid 6 Sample.dphi :=
  ((((Grid.certified1280.dphi.slice (i:=113) (m:=1) (by decide +kernel)).append (Grid.certified3072.dphi.slice (i:=149) (m:=1) (by decide +kernel))).append ((Grid.certified4608.dphi.slice (i:=46) (m:=1) (by decide +kernel)).append (Grid.certified1280.dphi.slice (i:=113) (m:=1) (by decide +kernel)))).append ((Grid.certified2816.dphi.slice (i:=78) (m:=1) (by decide +kernel)).append (Grid.certified768.dphi.slice (i:=52) (m:=1) (by decide +kernel))))
private def q9xRead12 : Source := ((((Grid.aux4352.phi.slice 194 1).append 1 (Grid.aux4864.phi.slice 184 1)).append 2 ((Grid.aux6144.phi.slice 235 1).append 1 (Grid.aux3840.phi.slice 47 1))).append 4 ((Grid.aux4864.phi.slice 104 1).append 1 (Grid.aux3072.phi.slice 0 1)))
private theorem q9xRead12Ok : q9xRead12.Valid 6 Sample.phi :=
  ((((Grid.certified4352.phi.slice (i:=194) (m:=1) (by decide +kernel)).append (Grid.certified4864.phi.slice (i:=184) (m:=1) (by decide +kernel))).append ((Grid.certified6144.phi.slice (i:=235) (m:=1) (by decide +kernel)).append (Grid.certified3840.phi.slice (i:=47) (m:=1) (by decide +kernel)))).append ((Grid.certified4864.phi.slice (i:=104) (m:=1) (by decide +kernel)).append (Grid.certified3072.phi.slice (i:=0) (m:=1) (by decide +kernel))))
private def q9xRead13 : Source := ((((Grid.aux4352.dphi.slice 194 1).append 1 (Grid.aux4864.dphi.slice 184 1)).append 2 ((Grid.aux6144.dphi.slice 235 1).append 1 (Grid.aux3840.dphi.slice 47 1))).append 4 ((Grid.aux4864.dphi.slice 104 1).append 1 (Grid.aux3072.dphi.slice 0 1)))
private theorem q9xRead13Ok : q9xRead13.Valid 6 Sample.dphi :=
  ((((Grid.certified4352.dphi.slice (i:=194) (m:=1) (by decide +kernel)).append (Grid.certified4864.dphi.slice (i:=184) (m:=1) (by decide +kernel))).append ((Grid.certified6144.dphi.slice (i:=235) (m:=1) (by decide +kernel)).append (Grid.certified3840.dphi.slice (i:=47) (m:=1) (by decide +kernel)))).append ((Grid.certified4864.dphi.slice (i:=104) (m:=1) (by decide +kernel)).append (Grid.certified3072.dphi.slice (i:=0) (m:=1) (by decide +kernel))))
private def q9xRead14 : Source := ((((Grid.aux4352.dphi.slice 195 1).append 1 (Grid.aux4864.dphi.slice 185 1)).append 2 ((Grid.aux6144.dphi.slice 236 1).append 1 (Grid.aux3840.dphi.slice 48 1))).append 4 ((Grid.aux4864.dphi.slice 105 1).append 1 (Grid.aux3072.dphi.slice 1 1)))
private theorem q9xRead14Ok : q9xRead14.Valid 6 Sample.dphi :=
  ((((Grid.certified4352.dphi.slice (i:=195) (m:=1) (by decide +kernel)).append (Grid.certified4864.dphi.slice (i:=185) (m:=1) (by decide +kernel))).append ((Grid.certified6144.dphi.slice (i:=236) (m:=1) (by decide +kernel)).append (Grid.certified3840.dphi.slice (i:=48) (m:=1) (by decide +kernel)))).append ((Grid.certified4864.dphi.slice (i:=105) (m:=1) (by decide +kernel)).append (Grid.certified3072.dphi.slice (i:=1) (m:=1) (by decide +kernel))))
private def q9xRead15 : Source := ((((Grid.aux1280.sinc.slice 112 1).append 1 (Grid.aux3072.sinc.slice 148 1)).append 2 ((Grid.aux4608.sinc.slice 45 1).append 1 (Grid.aux1280.sinc.slice 112 1))).append 4 ((Grid.aux2816.sinc.slice 77 1).append 1 (Grid.aux768.sinc.slice 51 1)))
private theorem q9xRead15Ok : q9xRead15.Valid 6 Sample.sinc :=
  ((((Grid.certified1280.sinc.slice (i:=112) (m:=1) (by decide +kernel)).append (Grid.certified3072.sinc.slice (i:=148) (m:=1) (by decide +kernel))).append ((Grid.certified4608.sinc.slice (i:=45) (m:=1) (by decide +kernel)).append (Grid.certified1280.sinc.slice (i:=112) (m:=1) (by decide +kernel)))).append ((Grid.certified2816.sinc.slice (i:=77) (m:=1) (by decide +kernel)).append (Grid.certified768.sinc.slice (i:=51) (m:=1) (by decide +kernel))))
private def q9xRead16 : Source := ((((Grid.aux4352.sinc.slice 195 1).append 1 (Grid.aux4864.sinc.slice 185 1)).append 2 ((Grid.aux6144.sinc.slice 236 1).append 1 (Grid.aux3840.sinc.slice 48 1))).append 4 ((Grid.aux4864.sinc.slice 105 1).append 1 (Grid.aux3072.sinc.slice 1 1)))
private theorem q9xRead16Ok : q9xRead16.Valid 6 Sample.sinc :=
  ((((Grid.certified4352.sinc.slice (i:=195) (m:=1) (by decide +kernel)).append (Grid.certified4864.sinc.slice (i:=185) (m:=1) (by decide +kernel))).append ((Grid.certified6144.sinc.slice (i:=236) (m:=1) (by decide +kernel)).append (Grid.certified3840.sinc.slice (i:=48) (m:=1) (by decide +kernel)))).append ((Grid.certified4864.sinc.slice (i:=105) (m:=1) (by decide +kernel)).append (Grid.certified3072.sinc.slice (i:=1) (m:=1) (by decide +kernel))))
private def q9xRead17 : Source := ((((Grid.aux1280.th.slice 112 1).append 1 (Grid.aux3072.th.slice 148 1)).append 2 ((Grid.aux4608.th.slice 45 1).append 1 (Grid.aux1280.th.slice 112 1))).append 4 ((Grid.aux2816.th.slice 77 1).append 1 (Grid.aux768.th.slice 51 1)))
private theorem q9xRead17Ok : q9xRead17.Valid 6 Sample.th :=
  ((((Grid.certified1280.th.slice (i:=112) (m:=1) (by decide +kernel)).append (Grid.certified3072.th.slice (i:=148) (m:=1) (by decide +kernel))).append ((Grid.certified4608.th.slice (i:=45) (m:=1) (by decide +kernel)).append (Grid.certified1280.th.slice (i:=112) (m:=1) (by decide +kernel)))).append ((Grid.certified2816.th.slice (i:=77) (m:=1) (by decide +kernel)).append (Grid.certified768.th.slice (i:=51) (m:=1) (by decide +kernel))))
private def q9xRead18 : Source := ((((Grid.aux4352.th.slice 195 1).append 1 (Grid.aux4864.th.slice 185 1)).append 2 ((Grid.aux6144.th.slice 236 1).append 1 (Grid.aux3840.th.slice 48 1))).append 4 ((Grid.aux4864.th.slice 105 1).append 1 (Grid.aux3072.th.slice 1 1)))
private theorem q9xRead18Ok : q9xRead18.Valid 6 Sample.th :=
  ((((Grid.certified4352.th.slice (i:=195) (m:=1) (by decide +kernel)).append (Grid.certified4864.th.slice (i:=185) (m:=1) (by decide +kernel))).append ((Grid.certified6144.th.slice (i:=236) (m:=1) (by decide +kernel)).append (Grid.certified3840.th.slice (i:=48) (m:=1) (by decide +kernel)))).append ((Grid.certified4864.th.slice (i:=105) (m:=1) (by decide +kernel)).append (Grid.certified3072.th.slice (i:=1) (m:=1) (by decide +kernel))))
def q9xInput : Cubes := ⟨⟨⟨packedWord(6,41,288230376151711744,0xc00000000060000000006000000000240000000012000000000),true⟩,⟨packedWord(6,41,288231200785432576,0xc0000000003000000000480000000018000000000c000000000),true⟩⟩,⟨⟨packedWord(6,38,288230596054037299,0x8f5c28f5c63d70a3d718f5c28f5c63d70a3d71),true⟩,⟨packedWord(6,38,288230749985665188,0x8f5c28f5c40000000008f5c28f5c63d70a3d718f5c28f5c63d70a3d71),true⟩⟩,⟨⟨packedWord(6,42,288231475663339520,0x2884000000400000000002577b4b4b4a53fe1e1e1e00000000000),true⟩,⟨packedWord(6,43,288232918646028408,0x29803c3c3c8bc087878790329cf0f0f0ed7bf8787874a7fc3c3c3c00000000000),true⟩⟩,⟨⟨packedWord(6,0,288231475663339520,0x0),true⟩,⟨packedWord(6,40,288231603974760316,0x97ec2857fd660b36b0d50c8308678a227022af5a00000000000000000000),true⟩⟩⟩
def q9xContract : ContractData := ⟨⟨q9xRead1,q9xRead2⟩,⟨⟨packedWord(6,38,288230376151711744,0x3f80000002be000000088c0000002230000000),true⟩,⟨q9xRead3,q9xRead4⟩⟩,⟨⟨packedWord(6,39,288230376151711744,0x49800000005a2000000145400000022400000004480000000),true⟩,⟨q9xRead5,q9xRead6⟩⟩,⟨packedWord(6,40,288232666800936275,0xdb9b9b9b9c0000000000000000000000000000000000000000),packedWord(6,42,288233610009440496,0x83c3c3c3c5a0f0f0f0f16000000000000000000000000000000000000000000)⟩,⟨q9xRead7,q9xRead8⟩,⟨⟨q9xRead9,⟨q9xRead10,q9xRead11⟩⟩,⟨q9xRead12,⟨q9xRead13,q9xRead14⟩⟩⟩,⟨q9xRead15,q9xRead16⟩,⟨q9xRead17,q9xRead18⟩,⟨⟨packedWord(6,37,288231475663339520,0x1be65cfa14),packedWord(6,46,288231475663339520,0x20b6b7da5504)⟩,⟨packedWord(6,39,288231521476324008,0x6dcdcdcdcd000000000000000000000000000000201df6546),packedWord(6,41,288232546839475501,0x26494f54d0177ff6f9ed005d7a732368108f63c5f8000000000043d60c1c27)⟩,⟨packedWord(6,39,288230557456044568,0xd06d7d9158000000000630381715836b3fffe60e34bb2ad6c47eb8371f),packedWord(6,40,288230687431752342,0xb78643856a0000000000b78643856a0421b10b59263b904ea2b78643856a)⟩,⟨packedWord(6,0,288230376151711744,0x0),true⟩,⟨packedWord(6,40,288231552779090050,0x4c0163115ca2e90a1a4a1b064840935e8cb21b3d3e38f310460000000000),true⟩⟩⟩
theorem q9xContractValid : q9xContract.Valid 6 := ⟨⟨q9xRead1Ok,q9xRead2Ok⟩,⟨q9xRead3Ok,q9xRead4Ok⟩,⟨q9xRead5Ok,q9xRead6Ok⟩,⟨q9xRead7Ok,q9xRead8Ok⟩,⟨⟨q9xRead9Ok,⟨q9xRead10Ok,q9xRead11Ok⟩⟩,⟨q9xRead12Ok,⟨q9xRead13Ok,q9xRead14Ok⟩⟩⟩,⟨q9xRead15Ok,q9xRead16Ok⟩,⟨q9xRead17Ok,q9xRead18Ok⟩⟩
theorem q9xCheck : Quick.ContractData.empty q9xContract 6 .post q9xInput = true := by decide +kernel
theorem q9xDone  : Solved pWide .post 1 6 q9xInput := Quick.empty q9xContractValid q9xCheck
end FreeOrder.FullInfo.Packed.GenWidePost
