import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page07
import FreeOrder.FullInfo.AuxGrid.Page08
import FreeOrder.FullInfo.AuxGrid.Page09
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page05
import FreeOrder.FullInfo.PriceGrid.Page06
import FreeOrder.FullInfo.MidTenPanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.BatchLinks
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenMidTenPost
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q17xRead1 : Source := (((Grid.page10752.discount.slice 0 1).append 1 (Grid.page11776.discount.slice 128 1)).append 2 ((Grid.page12288.discount.pull 2 0x0).append 2 (Grid.page10752.discount.slice 0 1)))
private theorem q17xRead1Ok : q17xRead1.Valid 5 Sample.v :=
  (((Grid.verified10752.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified11776.1.slice (i:=128) (m:=1) (by decide +kernel))).append ((Grid.verified12288.1.pullFull 2 0x0).append (Grid.verified10752.1.slice (i:=0) (m:=1) (by decide +kernel))))
private def q17xRead2 : Source := (((Grid.page10752.discount.slice 384 1).append 1 (Grid.page12288.discount.pull 3 0x6030000)).append 4 (Grid.page11264.discount.slice 256 1))
private theorem q17xRead2Ok : q17xRead2.Valid 5 Sample.v :=
  (((Grid.verified10752.1.slice (i:=384) (m:=1) (by decide +kernel)).append (Grid.verified12288.1.pullFull 3 0x6030000)).append (Grid.verified11264.1.slice (i:=256) (m:=1) (by decide +kernel)))
private def q17xRead3 : Source := (Grid.page0.discount.pull 5 0x170ce54b374c)
private theorem q17xRead3Ok : q17xRead3.Valid 5 Sample.v :=
  (Grid.verified0.1.pullFull 5 0x170ce54b374c)
private def q17xRead4 : Source := (Grid.page0.discount.pull 5 0x171ced4f394d)
private theorem q17xRead4Ok : q17xRead4.Valid 5 Sample.v :=
  (Grid.verified0.1.pullFull 5 0x171ced4f394d)
private def q17xRead5 : Source := (((Grid.page3072.discount.pull 2 0x183ee).append 2 (Grid.page3584.discount.slice 15 1)).append 3 (Grid.page3072.discount.pull 2 0x156c6))
private theorem q17xRead5Ok : q17xRead5.Valid 5 Sample.v :=
  (((Grid.verified3072.1.pullFull 2 0x183ee).append (Grid.verified3584.1.slice (i:=15) (m:=1) (by decide +kernel))).append (Grid.verified3072.1.pullFull 2 0x156c6))
private def q17xRead6 : Source := (((Grid.page3072.discount.pull 2 0x185ef).append 2 (Grid.page3584.discount.slice 16 1)).append 3 (Grid.page3072.discount.pull 2 0x158c7))
private theorem q17xRead6Ok : q17xRead6.Valid 5 Sample.v :=
  (((Grid.verified3072.1.pullFull 2 0x185ef).append (Grid.verified3584.1.slice (i:=16) (m:=1) (by decide +kernel))).append (Grid.verified3072.1.pullFull 2 0x158c7))
private def q17xRead7 : Source := ((Grid.page3072.discount.append 512 Grid.page2560.discount).append 1024 Grid.page2048.discount)
private theorem q17xRead7Ok : q17xRead7.Valid 1536 Sample.v := ((Grid.verified3072.1.append Grid.verified2560.1).append Grid.verified2048.1)
private def q17xRead8 : Source := (q17xRead7.block 5 0x5ab0346008f0341006e)
private theorem q17xRead8Ok : q17xRead8.Valid 5 Sample.v := (q17xRead7Ok.block (m:=5) (code:=0x5ab0346008f0341006e) (by decide +kernel))
private def q17xRead9 : Source := (((Grid.aux7424.phi.slice 146 1).append 1 (Grid.aux8960.phi.pull 2 0xe23f)).append 3 ((Grid.aux9216.phi.slice 186 1).append 1 (Grid.aux8192.phi.slice 85 1)))
private theorem q17xRead9Ok : q17xRead9.Valid 5 Sample.phi :=
  (((Grid.certified7424.phi.slice (i:=146) (m:=1) (by decide +kernel)).append (Grid.certified8960.phi.short 2 0xe23f (by decide +kernel))).append ((Grid.certified9216.phi.slice (i:=186) (m:=1) (by decide +kernel)).append (Grid.certified8192.phi.slice (i:=85) (m:=1) (by decide +kernel))))
private def q17xRead10 : Source := (((Grid.aux7424.dphi.slice 146 1).append 1 (Grid.aux8960.dphi.pull 2 0xe23f)).append 3 ((Grid.aux9216.dphi.slice 186 1).append 1 (Grid.aux8192.dphi.slice 85 1)))
private theorem q17xRead10Ok : q17xRead10.Valid 5 Sample.dphi :=
  (((Grid.certified7424.dphi.slice (i:=146) (m:=1) (by decide +kernel)).append (Grid.certified8960.dphi.short 2 0xe23f (by decide +kernel))).append ((Grid.certified9216.dphi.slice (i:=186) (m:=1) (by decide +kernel)).append (Grid.certified8192.dphi.slice (i:=85) (m:=1) (by decide +kernel))))
private def q17xRead11 : Source := (((Grid.aux7424.dphi.slice 147 1).append 1 (Grid.aux8960.dphi.pull 2 0xe440)).append 3 ((Grid.aux9216.dphi.slice 187 1).append 1 (Grid.aux8192.dphi.slice 86 1)))
private theorem q17xRead11Ok : q17xRead11.Valid 5 Sample.dphi :=
  (((Grid.certified7424.dphi.slice (i:=147) (m:=1) (by decide +kernel)).append (Grid.certified8960.dphi.short 2 0xe440 (by decide +kernel))).append ((Grid.certified9216.dphi.slice (i:=187) (m:=1) (by decide +kernel)).append (Grid.certified8192.dphi.slice (i:=86) (m:=1) (by decide +kernel))))
private def q17xRead12 : Source := (((Grid.aux7424.sinc.slice 146 1).append 1 (Grid.aux8960.sinc.pull 2 0xe23f)).append 3 ((Grid.aux9216.sinc.slice 186 1).append 1 (Grid.aux8192.sinc.slice 85 1)))
private theorem q17xRead12Ok : q17xRead12.Valid 5 Sample.sinc :=
  (((Grid.certified7424.sinc.slice (i:=146) (m:=1) (by decide +kernel)).append (Grid.certified8960.sinc.short 2 0xe23f (by decide +kernel))).append ((Grid.certified9216.sinc.slice (i:=186) (m:=1) (by decide +kernel)).append (Grid.certified8192.sinc.slice (i:=85) (m:=1) (by decide +kernel))))
private def q17xRead13 : Source := (((Grid.aux7424.sinc.slice 147 1).append 1 (Grid.aux8960.sinc.pull 2 0xe440)).append 3 ((Grid.aux9216.sinc.slice 187 1).append 1 (Grid.aux8192.sinc.slice 86 1)))
private theorem q17xRead13Ok : q17xRead13.Valid 5 Sample.sinc :=
  (((Grid.certified7424.sinc.slice (i:=147) (m:=1) (by decide +kernel)).append (Grid.certified8960.sinc.short 2 0xe440 (by decide +kernel))).append ((Grid.certified9216.sinc.slice (i:=187) (m:=1) (by decide +kernel)).append (Grid.certified8192.sinc.slice (i:=86) (m:=1) (by decide +kernel))))
private def q17xRead14 : Source := (((Grid.aux7424.th.slice 146 1).append 1 (Grid.aux8960.th.pull 2 0xe23f)).append 3 ((Grid.aux9216.th.slice 186 1).append 1 (Grid.aux8192.th.slice 85 1)))
private theorem q17xRead14Ok : q17xRead14.Valid 5 Sample.th :=
  (((Grid.certified7424.th.slice (i:=146) (m:=1) (by decide +kernel)).append (Grid.certified8960.th.short 2 0xe23f (by decide +kernel))).append ((Grid.certified9216.th.slice (i:=186) (m:=1) (by decide +kernel)).append (Grid.certified8192.th.slice (i:=85) (m:=1) (by decide +kernel))))
private def q17xRead15 : Source := (((Grid.aux7424.th.slice 147 1).append 1 (Grid.aux8960.th.pull 2 0xe440)).append 3 ((Grid.aux9216.th.slice 187 1).append 1 (Grid.aux8192.th.slice 86 1)))
private theorem q17xRead15Ok : q17xRead15.Valid 5 Sample.th :=
  (((Grid.certified7424.th.slice (i:=147) (m:=1) (by decide +kernel)).append (Grid.certified8960.th.short 2 0xe440 (by decide +kernel))).append ((Grid.certified9216.th.slice (i:=187) (m:=1) (by decide +kernel)).append (Grid.certified8192.th.slice (i:=86) (m:=1) (by decide +kernel))))
def q17xInput : Cubes := ⟨⟨⟨packedWord(5,39,288233262369734656,0xc00000000180000000024000000000000000000),true⟩,⟨packedWord(5,39,288233365448949760,0x1800000000c00000000180000000024000000000000000000),true⟩⟩,⟨⟨packedWord(5,35,288230546576014049,0x3d70a3d71f5c28f5c4000000003d70a3d71000000000),true⟩,⟨packedWord(5,35,288230563068688466,0x7ae147ae2f5c28f5c4000000003d70a3d71000000000),true⟩⟩,⟨⟨packedWord(5,42,288243685967752685,0x1c52d7203ce54c36db6e6000000000000000000000),true⟩,⟨packedWord(5,42,288244151220208698,0x761c0d99e03e5703667825e0c6318cb1b815dc0d280000000000),true⟩⟩,⟨⟨packedWord(5,38,288231912618702699,0x1272c64aefc61da0114000000000049908f13f),true⟩,⟨packedWord(5,38,288232011601140151,0x1e975b41ffb5a1a40f77c1818e625779c903644000000000),true⟩⟩⟩
def q17xContract : ContractData := ⟨⟨q17xRead1,q17xRead2⟩,⟨⟨packedWord(5,35,288230465272283136,0x240000000a0000000018000000278000000000000000),true⟩,⟨q17xRead3,q17xRead4⟩⟩,⟨⟨packedWord(5,37,288231246687895552,0xd800000059000000002c0000001430000000),true⟩,⟨q17xRead5,q17xRead6⟩⟩,⟨packedWord(5,40,288235873709850604,0xe1e1e1e1f30000000000e1e1e1e1f3),packedWord(5,41,288236319457807818,0x7a193bd416000000000042f5104b04400000000010bd4412c11)⟩,⟨q17xRead8,q17xRead5⟩,⟨⟨q17xRead9,⟨q17xRead10,q17xRead11⟩⟩,⟨q17xRead9,⟨q17xRead10,q17xRead11⟩⟩⟩,⟨q17xRead12,q17xRead13⟩,⟨q17xRead14,q17xRead15⟩,⟨⟨packedWord(5,36,288231704876035589,0xcbfa870e7ba9aaea29000000000bdcbaf4fc10d19bf4c),packedWord(5,38,288231764567299965,0x29be1b44d23e0cf0c7840000000003f1f5ab814162bb002d)⟩,⟨packedWord(5,40,288233931024470296,0x1ce609edc4ce768a39a21c8d78fb36cbd95f1a37),packedWord(5,40,288234473216729615,0x526f914682005c94cadad5043236910000000000d240bb5371)⟩,⟨packedWord(5,34,288230453089653135,0x39f7eb22cae039170000000000e57aa0bc38e820c6c),packedWord(5,34,288230452314616937,0x36a34a2c1aad0a306400000000da8d28b076a34a2c1)⟩,⟨packedWord(5,0,288230376151711744,0x0),true⟩,⟨packedWord(5,38,288232682957248122,0xb422777c90fa4b808b309d60786400000000015d9c232c2),true⟩⟩⟩
theorem q17xContractValid : q17xContract.Valid 5 := ⟨⟨q17xRead1Ok,q17xRead2Ok⟩,⟨q17xRead3Ok,q17xRead4Ok⟩,⟨q17xRead5Ok,q17xRead6Ok⟩,⟨q17xRead8Ok,q17xRead5Ok⟩,⟨⟨q17xRead9Ok,⟨q17xRead10Ok,q17xRead11Ok⟩⟩,⟨q17xRead9Ok,⟨q17xRead10Ok,q17xRead11Ok⟩⟩⟩,⟨q17xRead12Ok,q17xRead13Ok⟩,⟨q17xRead14Ok,q17xRead15Ok⟩⟩
theorem q17xCheck : Quick.ContractData.empty q17xContract 5 .post q17xInput = true := by decide +kernel
theorem q17xDone  : Solved pMidTen .post 1 5 q17xInput := Quick.empty q17xContractValid q17xCheck
end FreeOrder.FullInfo.Packed.GenMidTenPost
