import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page36
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.HighGrid.Tile49152
import FreeOrder.FullInfo.HighGrid.Tile65536
import FreeOrder.FullInfo.HighGrid.Tile71680
import FreeOrder.FullInfo.HighGrid.Tile73728
import FreeOrder.FullInfo.HighGrid.Tile77824
import FreeOrder.FullInfo.HighGrid.Tile83968
import FreeOrder.FullInfo.HighGrid.Tile89600
import FreeOrder.FullInfo.HighGrid.Tile90112
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.PriceGrid.Page04
import FreeOrder.FullInfo.PriceGrid.Page11
import FreeOrder.FullInfo.PriceGrid.Page17
import FreeOrder.FullInfo.PriceGrid.Page20
import FreeOrder.FullInfo.PriceGrid.Page23
import FreeOrder.FullInfo.PriceGrid.Page26
import FreeOrder.FullInfo.PriceGrid.Page29
import FreeOrder.FullInfo.PriceGrid.Page33
import FreeOrder.FullInfo.PriceGrid.Page34
import FreeOrder.FullInfo.PriceGrid.Page36
import FreeOrder.FullInfo.PriceGrid.Page37
import FreeOrder.FullInfo.PriceGrid.Page39
import FreeOrder.FullInfo.PriceGrid.Page40
import FreeOrder.FullInfo.PriceGrid.Page42
import FreeOrder.FullInfo.PriceGrid.Page43
import FreeOrder.FullInfo.PriceGrid.Page45
import FreeOrder.FullInfo.PriceGrid.Page46
import FreeOrder.FullInfo.PriceGrid.Page48
import FreeOrder.FullInfo.MiddleTwo
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenTwoLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q194xRead1 : Source := (((Grid.page92160.discount.append 512 Grid.page67584.discount).append 1024 (Grid.page73728.discount.append 512 Grid.page79872.discount)).append 2048 Grid.page86016.discount)
private theorem q194xRead1Ok : q194xRead1.Valid 2560 Sample.v := (((Grid.verified92160.1.append Grid.verified67584.1).append (Grid.verified73728.1.append Grid.verified79872.1)).append Grid.verified86016.1)
private def q194xRead2 : Source := (q194xRead1.block 19 0x80008000800060006000600040004000400020002000200000000000000000000000000)
private theorem q194xRead2Ok : q194xRead2.Valid 19 Sample.v := (q194xRead1Ok.block (m:=19) (code:=0x80008000800060006000600040004000400020002000200000000000000000000000000) (by decide +kernel))
private def q194xRead3 : Source := (((Grid.page98304.discount.append 512 Grid.page73728.discount).append 1024 (Grid.page79872.discount.append 512 Grid.page86016.discount)).append 2048 Grid.page92160.discount)
private theorem q194xRead3Ok : q194xRead3.Valid 2560 Sample.v := (((Grid.verified98304.1.append Grid.verified73728.1).append (Grid.verified79872.1.append Grid.verified86016.1)).append Grid.verified92160.1)
private def q194xRead4 : Source := (q194xRead3.block 19 0x80008000800060006000600040004000400020002000200000000000000000000000000)
private theorem q194xRead4Ok : q194xRead4.Valid 19 Sample.v := (q194xRead3Ok.block (m:=19) (code:=0x80008000800060006000600040004000400020002000200000000000000000000000000) (by decide +kernel))
private def q194xRead5 : Source := (Grid.page0.discount.pull 19 0x6030180c06030180c06030180c0604221108603018)
private theorem q194xRead5Ok : q194xRead5.Valid 19 Sample.v :=
  (Grid.verified0.1.pullFull 19 0x6030180c06030180c06030180c0604221108603018)
private def q194xRead6 : Source := (Grid.page0.discount.pull 19 0x6432190c86432190c86432190c8644422110643219)
private theorem q194xRead6Ok : q194xRead6.Valid 19 Sample.v :=
  (Grid.verified0.1.pullFull 19 0x6432190c86432190c86432190c8644422110643219)
private def q194xRead7 : Source := ((Grid.page8192.discount.pull 3 0x4522914).append 3 (Grid.page7680.discount.pull 16 0xa5d2e974ba5d2e974ba5d2e974ba5d2e974b))
private theorem q194xRead7Ok : q194xRead7.Valid 19 Sample.v :=
  ((Grid.verified8192.1.pullFull 3 0x4522914).append (Grid.verified7680.1.pullFull 16 0xa5d2e974ba5d2e974ba5d2e974ba5d2e974b))
private def q194xRead8 : Source := ((Grid.page8192.discount.pull 3 0x4562b15).append 3 (Grid.page7680.discount.pull 16 0xa6532994ca6532994ca6532994ca6532994c))
private theorem q194xRead8Ok : q194xRead8.Valid 19 Sample.v :=
  ((Grid.verified8192.1.pullFull 3 0x4562b15).append (Grid.verified7680.1.pullFull 16 0xa6532994ca6532994ca6532994ca6532994c))
private def q194xRead9 : Source := ((Grid.page2048.discount.pull 3 0x4522914).append 3 (Grid.page1536.discount.pull 16 0xa5d2e974ba5d2e974ba5d2e974ba5d2e974b))
private theorem q194xRead9Ok : q194xRead9.Valid 19 Sample.v :=
  ((Grid.verified2048.1.pullFull 3 0x4522914).append (Grid.verified1536.1.pullFull 16 0xa5d2e974ba5d2e974ba5d2e974ba5d2e974b))
private def q194xRead10 : Source := (((Grid.page60928.discount.append 512 Grid.page48640.discount).append 1024 (Grid.page36352.discount.append 512 Grid.page42496.discount)).append 2048 (Grid.page54784.discount.append 512 Grid.page24064.discount))
private theorem q194xRead10Ok : q194xRead10.Valid 3072 Sample.v := (((Grid.verified60928.1.append Grid.verified48640.1).append (Grid.verified36352.1.append Grid.verified42496.1)).append (Grid.verified54784.1.append Grid.verified24064.1))
private def q194xRead11 : Source := (q194xRead10.block 19 0xbd409d109d109d103d103d103d107d107d107d105d105d105d103c203c203c201d101d101d1)
private theorem q194xRead11Ok : q194xRead11.Valid 19 Sample.v := (q194xRead10Ok.block (m:=19) (code:=0xbd409d109d109d103d103d103d107d107d107d105d105d105d103c203c203c201d101d101d1) (by decide +kernel))
private def q194xRead12 : Source := (((Grid.aux36864.phi.pull 3 0xb85c2e).append 3 (Grid.aux49152.phi.pull 3 0xf47a3d)).append 6 ((Grid.aux36864.phi.pull 12 0x170b85c2e170b85c2e170b85c2e).append 12 (Grid.aux73728.phi.slice 43 1)))
private theorem q194xRead12Ok : q194xRead12.Valid 19 Sample.phi :=
  (((Grid.certified36864.phi.short 3 0xb85c2e (by decide +kernel)).append (Grid.certified49152.phi.short 3 0xf47a3d (by decide +kernel))).append ((Grid.certified36864.phi.short 12 0x170b85c2e170b85c2e170b85c2e (by decide +kernel)).append (Grid.certified73728.phi.slice (i:=43) (m:=1) (by decide +kernel))))
private def q194xRead13 : Source := (((Grid.aux36864.dphi.pull 3 0xb85c2e).append 3 (Grid.aux49152.dphi.pull 3 0xf47a3d)).append 6 ((Grid.aux36864.dphi.pull 12 0x170b85c2e170b85c2e170b85c2e).append 12 (Grid.aux73728.dphi.slice 43 1)))
private theorem q194xRead13Ok : q194xRead13.Valid 19 Sample.dphi :=
  (((Grid.certified36864.dphi.short 3 0xb85c2e (by decide +kernel)).append (Grid.certified49152.dphi.short 3 0xf47a3d (by decide +kernel))).append ((Grid.certified36864.dphi.short 12 0x170b85c2e170b85c2e170b85c2e (by decide +kernel)).append (Grid.certified73728.dphi.slice (i:=43) (m:=1) (by decide +kernel))))
private def q194xRead14 : Source := (((Grid.aux36864.dphi.pull 3 0xbc5e2f).append 3 (Grid.aux49152.dphi.pull 3 0xf87c3e)).append 6 ((Grid.aux36864.dphi.pull 12 0x178bc5e2f178bc5e2f178bc5e2f).append 12 (Grid.aux73728.dphi.slice 44 1)))
private theorem q194xRead14Ok : q194xRead14.Valid 19 Sample.dphi :=
  (((Grid.certified36864.dphi.short 3 0xbc5e2f (by decide +kernel)).append (Grid.certified49152.dphi.short 3 0xf87c3e (by decide +kernel))).append ((Grid.certified36864.dphi.short 12 0x178bc5e2f178bc5e2f178bc5e2f (by decide +kernel)).append (Grid.certified73728.dphi.slice (i:=44) (m:=1) (by decide +kernel))))
private def q194xRead15 : Source := (((Grid.aux89600.phi.append 256 Grid.aux90112.phi).append 512 (Grid.aux65536.phi.append 256 Grid.aux71680.phi)).append 1024 (Grid.aux77824.phi.append 256 Grid.aux83968.phi))
private theorem q194xRead15Ok : q194xRead15.Valid 1536 Sample.phi := (((Grid.certified89600.phi.append Grid.certified90112.phi).append (Grid.certified65536.phi.append Grid.certified71680.phi)).append (Grid.certified77824.phi.append Grid.certified83968.phi))
private def q194xRead16 : Source := (q194xRead15.block 19 0x1b505b505b505b504b504b504b503b503b503b502b502b502b501b501b501b500ec00ec00ec)
private theorem q194xRead16Ok : q194xRead16.Valid 19 Sample.phi := (q194xRead15Ok.block (m:=19) (code:=0x1b505b505b505b504b504b504b503b503b503b502b502b502b501b501b501b500ec00ec00ec) (by decide +kernel))
private def q194xRead17 : Source := (((Grid.aux89600.dphi.append 256 Grid.aux90112.dphi).append 512 (Grid.aux65536.dphi.append 256 Grid.aux71680.dphi)).append 1024 (Grid.aux77824.dphi.append 256 Grid.aux83968.dphi))
private theorem q194xRead17Ok : q194xRead17.Valid 1536 Sample.dphi := (((Grid.certified89600.dphi.append Grid.certified90112.dphi).append (Grid.certified65536.dphi.append Grid.certified71680.dphi)).append (Grid.certified77824.dphi.append Grid.certified83968.dphi))
private def q194xRead18 : Source := (q194xRead17.block 19 0x1b505b505b505b504b504b504b503b503b503b502b502b502b501b501b501b500ec00ec00ec)
private theorem q194xRead18Ok : q194xRead18.Valid 19 Sample.dphi := (q194xRead17Ok.block (m:=19) (code:=0x1b505b505b505b504b504b504b503b503b503b502b502b502b501b501b501b500ec00ec00ec) (by decide +kernel))
private def q194xRead19 : Source := (q194xRead17.block 19 0x1b605b605b605b604b604b604b603b603b603b602b602b602b601b601b601b600ed00ed00ed)
private theorem q194xRead19Ok : q194xRead19.Valid 19 Sample.dphi := (q194xRead17Ok.block (m:=19) (code:=0x1b605b605b605b604b604b604b603b603b603b602b602b602b601b601b601b600ed00ed00ed) (by decide +kernel))
private def q194xRead20 : Source := (((Grid.aux36864.sinc.pull 3 0xb85c2e).append 3 (Grid.aux49152.sinc.pull 3 0xf47a3d)).append 6 ((Grid.aux36864.sinc.pull 12 0x170b85c2e170b85c2e170b85c2e).append 12 (Grid.aux73728.sinc.slice 43 1)))
private theorem q194xRead20Ok : q194xRead20.Valid 19 Sample.sinc :=
  (((Grid.certified36864.sinc.short 3 0xb85c2e (by decide +kernel)).append (Grid.certified49152.sinc.short 3 0xf47a3d (by decide +kernel))).append ((Grid.certified36864.sinc.short 12 0x170b85c2e170b85c2e170b85c2e (by decide +kernel)).append (Grid.certified73728.sinc.slice (i:=43) (m:=1) (by decide +kernel))))
private def q194xRead21 : Source := (((Grid.aux89600.sinc.append 256 Grid.aux90112.sinc).append 512 (Grid.aux65536.sinc.append 256 Grid.aux71680.sinc)).append 1024 (Grid.aux77824.sinc.append 256 Grid.aux83968.sinc))
private theorem q194xRead21Ok : q194xRead21.Valid 1536 Sample.sinc := (((Grid.certified89600.sinc.append Grid.certified90112.sinc).append (Grid.certified65536.sinc.append Grid.certified71680.sinc)).append (Grid.certified77824.sinc.append Grid.certified83968.sinc))
private def q194xRead22 : Source := (q194xRead21.block 19 0x1b605b605b605b604b604b604b603b603b603b602b602b602b601b601b601b600ed00ed00ed)
private theorem q194xRead22Ok : q194xRead22.Valid 19 Sample.sinc := (q194xRead21Ok.block (m:=19) (code:=0x1b605b605b605b604b604b604b603b603b603b602b602b602b601b601b601b600ed00ed00ed) (by decide +kernel))
private def q194xRead23 : Source := (((Grid.aux36864.th.pull 3 0xb85c2e).append 3 (Grid.aux49152.th.pull 3 0xf47a3d)).append 6 ((Grid.aux36864.th.pull 12 0x170b85c2e170b85c2e170b85c2e).append 12 (Grid.aux73728.th.slice 43 1)))
private theorem q194xRead23Ok : q194xRead23.Valid 19 Sample.th :=
  (((Grid.certified36864.th.short 3 0xb85c2e (by decide +kernel)).append (Grid.certified49152.th.short 3 0xf47a3d (by decide +kernel))).append ((Grid.certified36864.th.short 12 0x170b85c2e170b85c2e170b85c2e (by decide +kernel)).append (Grid.certified73728.th.slice (i:=43) (m:=1) (by decide +kernel))))
private def q194xRead24 : Source := (((Grid.aux89600.th.append 256 Grid.aux90112.th).append 512 (Grid.aux65536.th.append 256 Grid.aux71680.th)).append 1024 (Grid.aux77824.th.append 256 Grid.aux83968.th))
private theorem q194xRead24Ok : q194xRead24.Valid 1536 Sample.th := (((Grid.certified89600.th.append Grid.certified90112.th).append (Grid.certified65536.th.append Grid.certified71680.th)).append (Grid.certified77824.th.append Grid.certified83968.th))
private def q194xRead25 : Source := (q194xRead24.block 19 0x1b605b605b605b604b604b604b603b603b603b602b602b602b601b601b601b600ed00ed00ed)
private theorem q194xRead25Ok : q194xRead25.Valid 19 Sample.th := (q194xRead24Ok.block (m:=19) (code:=0x1b605b605b605b604b604b604b603b603b603b602b602b602b601b601b601b600ed00ed00ed) (by decide +kernel))
private def q194xRead26 : Source := (((Grid.page95232.discount.append 512 Grid.page70656.discount).append 1024 (Grid.page76800.discount.append 512 Grid.page82944.discount)).append 2048 Grid.page89088.discount)
private theorem q194xRead26Ok : q194xRead26.Valid 2560 Sample.v := (((Grid.verified95232.1.append Grid.verified70656.1).append (Grid.verified76800.1.append Grid.verified82944.1)).append Grid.verified89088.1)
private def q194xRead27 : Source := (q194xRead26.block 19 0x80008000800060006000600040004000400020002000200000000000000000000000000)
private theorem q194xRead27Ok : q194xRead27.Valid 19 Sample.v := (q194xRead26Ok.block (m:=19) (code:=0x80008000800060006000600040004000400020002000200000000000000000000000000) (by decide +kernel))
private def q194xRead28 : Source := (((Grid.page92160.price.append 512 Grid.page67584.price).append 1024 (Grid.page73728.price.append 512 Grid.page79872.price)).append 2048 Grid.page86016.price)
private theorem q194xRead28Ok : q194xRead28.Valid 2560 Sample.U := (((Grid.verified92160.2.append Grid.verified67584.2).append (Grid.verified73728.2.append Grid.verified79872.2)).append Grid.verified86016.2)
private def q194xRead29 : Source := (q194xRead28.block 19 0x80008000800060006000600040004000400020002000200000000000000000000000000)
private theorem q194xRead29Ok : q194xRead29.Valid 19 Sample.U := (q194xRead28Ok.block (m:=19) (code:=0x80008000800060006000600040004000400020002000200000000000000000000000000) (by decide +kernel))
private def q194xRead30 : Source := (((Grid.page98304.price.append 512 Grid.page73728.price).append 1024 (Grid.page79872.price.append 512 Grid.page86016.price)).append 2048 Grid.page92160.price)
private theorem q194xRead30Ok : q194xRead30.Valid 2560 Sample.U := (((Grid.verified98304.2.append Grid.verified73728.2).append (Grid.verified79872.2.append Grid.verified86016.2)).append Grid.verified92160.2)
private def q194xRead31 : Source := (q194xRead30.block 19 0x1080108010801060106010601040104010401020102010201000100010001000100010001)
private theorem q194xRead31Ok : q194xRead31.Valid 19 Sample.U := (q194xRead30Ok.block (m:=19) (code:=0x1080108010801060106010601040104010401020102010201000100010001000100010001) (by decide +kernel))
private def q194xRead32 : Source := (((Grid.page95232.price.append 512 Grid.page70656.price).append 1024 (Grid.page76800.price.append 512 Grid.page82944.price)).append 2048 Grid.page89088.price)
private theorem q194xRead32Ok : q194xRead32.Valid 2560 Sample.U := (((Grid.verified95232.2.append Grid.verified70656.2).append (Grid.verified76800.2.append Grid.verified82944.2)).append Grid.verified89088.2)
private def q194xRead33 : Source := (q194xRead32.block 19 0x80008000800060006000600040004000400020002000200000000000000000000000000)
private theorem q194xRead33Ok : q194xRead33.Valid 19 Sample.U := (q194xRead32Ok.block (m:=19) (code:=0x80008000800060006000600040004000400020002000200000000000000000000000000) (by decide +kernel))
private def q194xRead34 : Source := (q194xRead32.block 19 0x1080108010801060106010601040104010401020102010201000100010001000100010001)
private theorem q194xRead34Ok : q194xRead34.Valid 19 Sample.U := (q194xRead32Ok.block (m:=19) (code:=0x1080108010801060106010601040104010401020102010201000100010001000100010001) (by decide +kernel))
private def q194xRead35 : Source := (Grid.page0.discount.pull 19 0x1b14a6c1aa94d835529b06aa5360d54a6c1aa10ac2a)
private theorem q194xRead35Ok : q194xRead35.Valid 19 Sample.v :=
  (Grid.verified0.1.pullFull 19 0x1b14a6c1aa94d835529b06aa5360d54a6c1aa10ac2a)
private def q194xRead36 : Source := (Grid.page0.discount.pull 19 0x24300b0006016000c02c001805800400f000601600)
private theorem q194xRead36Ok : q194xRead36.Valid 19 Sample.v :=
  (Grid.verified0.1.pullFull 19 0x24300b0006016000c02c001805800400f000601600)
def q194xInput : Cubes := ⟨⟨⟨packedWord(19,43,288248518093570048,0x18000000000240000000004800000000090000000000c00000000018000000000300000000003000000000060000000000c000000000000000000000000000000000000000003000000000060000000000c000000000180000000003000000000060000000000),true⟩,⟨packedWord(19,43,288250167361011712,0x18000000000240000000004800000000090000000000c00000000018000000000300000000003000000000060000000000c000000000000000000000000000000000000000003000000000060000000000c000000000180000000003000000000060000000000),true⟩⟩,⟨⟨packedWord(19,33,288230389345851277,0x20c49ba5f0624dd2f83126e978000000000000000000000000),true⟩,⟨packedWord(19,33,288230393743897788,0x4189374c20c49ba610624dd3083126e984189374c20c49ba610624dd3083126e984189374c20c49ba610624dd3083126e984189374c20c49ba610624dd3083126e980000000000000000000000000),true⟩⟩,⟨⟨packedWord(19,50,289056040664694784,0x2edf000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),true⟩,⟨packedWord(19,51,289880605666050048,0x176f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),true⟩⟩,⟨⟨packedWord(19,40,288230376151711744,0x800000000040000000000000000000800000000040000000000000000000800000000040000000000000000000800000000040000000000000000000800000000040000000000000000000800000000040000000000000000000),true⟩,⟨packedWord(19,40,288230651029618688,0x4000000000800000000040000000000000000000800000000040000000000000000000800000000040000000000000000000800000000040000000000000000000800000000040000000000000000000800000000040000000000000000000),true⟩⟩⟩
def q194xLeaf : LeafData := ⟨⟨⟨q194xRead2,q194xRead4⟩,⟨⟨packedWord(19,32,288230382594162688,0x900000009000000090000000000000000000000000000000),true⟩,⟨q194xRead5,q194xRead6⟩⟩,⟨⟨packedWord(19,37,288232526588149760,0x7240000003920000001c90000000),true⟩,⟨q194xRead7,q194xRead8⟩⟩,⟨packedWord(19,44,288285351733099344,0xc8000000b09c8000000b09c8000000b09),packedWord(19,45,288299095628449370,0x535555555dce9aaaaaaaee74d555555773a6aaaaaabb9d35555555dce9aaaaaaaee74d555555773a6aaaaaabb9d35555555dce9aaaaaaaee74d555555773a6aaaaaabb9d35555555dcc000000000000000000000000000000000535555555dce9aaaaaaaee74d555555773)⟩,⟨q194xRead9,q194xRead11⟩,⟨⟨q194xRead12,⟨q194xRead13,q194xRead14⟩⟩,⟨q194xRead16,⟨q194xRead18,q194xRead19⟩⟩⟩,⟨q194xRead20,q194xRead22⟩,⟨q194xRead23,q194xRead25⟩,⟨⟨packedWord(19,23,288231475663339520,0x1a5158c000010000020000040000a80001500002a0006a8000d50001aa0042e60085cc010b980001500002a00005400000000000000000),packedWord(19,38,288231996649171194,0x32b3630cb5cacd8c32d72b3630cb5cacd8c32d72b3630cb5cacd8c32d72b3630cb5cacd8c32d72b3630cb5cacd8c32d72b3630cb5cacd8c32d72b3630cb5cacd8c32d72b3630cb5cacd8c32d40000000000000000000000000000)⟩,⟨packedWord(19,44,288264022298809474,0x948b0d4833e948b0d4833e948b0d4833e),packedWord(19,45,288299095199846574,0x5280838626f29aace9dd0d94d5674ee86ca6ab3a77436535533c8126e9aa99e409374d54cf2049ba6a6b660d03d3535b30681e9a9ad98340f4d2c55bb93ca6962addc9e534b156ee4f00000000000000000000000000000000005355b4c373c69aada61b9e34d56d30dcf1)⟩,⟨packedWord(19,28,288230376750243142,0x7fd6cf77fd6cf77fd6cf77fd6cf77fd6cf77fd6cf7926892192689219268921d576430d576430d576430be449c2be449c2be449c27fd6cf77fd6cf77fd6cf7),packedWord(19,30,288230376884292158,0xae6d9deeb9b677bae6d9deeb9b677bae6d9deeb9b677bae6d9deeb9b677bae6d9deeb9b677bae6d9deeb9b677bae6d9deeb9b677bae6d9deeb9b677bae6d9deeb9b677b)⟩,⟨packedWord(19,0,288230376151711744,0x0),true⟩,⟨packedWord(19,42,288241480508389626,0xb380b854dfece02e1537fb380b854dfece02e1537fb380b854dfece02e1537fa8bdd2a36b2a2f74a8daca8bdd2a36b2147902f0ff851e40bc3fe147902f0ff26fa952bcb89bea54af2e26fa952bcbace02e1537fb380b854dfece02e1537f),true⟩⟩⟩,⟨⟨q194xRead27,none⟩,⟨⟨q194xRead29,q194xRead31⟩,⟨q194xRead33,q194xRead34⟩,q194xRead35,q194xRead36,⟨packedWord(19,15,288231475663339561,0x48809101220c6018c03181cde39bc737c140828105000000000000000000000000),packedWord(19,17,288231475663339708,0x50e02870143837781bbc0dde2057902bc815f246e9237491b80000000000000000000000000)⟩,⟨packedWord(19,24,288233595896593250,0xab4639a972d7a972d7a972d7a1d345a1d345a1d345823791823791823791000000000000000000ab4639ab4639ab4639ab4639ab4639ab4639),packedWord(19,24,288233595898478960,0xab4647a972e4a972e4a972e4a1d351a1d351a1d35182379b82379b82379b000000000000000000ab4647ab4647ab4647ab4647ab4647ab4647)⟩,⟨packedWord(19,22,288233595905127318,0x297ee8a43b4e90ed3a43b4e73b609ced8273b607e6f15f9bc57e6f140000000000000000a5fba297ee8a5fba297ee8a5fba297ee8),packedWord(19,22,288233595907013038,0x297eeba43b5a90ed6a43b5a73b639ced8e73b637e6f21f9bc87e6f200000000000000000a5fbae97eeba5fbae97eeba5fbae97eeb)⟩⟩,⟨⟨packedWord(19,28,288230376750243142,0x7fd6cf77fd6cf77fd6cf77fd6cf77fd6cf77fd6cf7926892192689219268921d576430d576430d576430be449c2be449c2be449c27fd6cf77fd6cf77fd6cf7),packedWord(19,30,288230376884292158,0xae6d9deeb9b677bae6d9deeb9b677bae6d9deeb9b677bae6d9deeb9b677bae6d9deeb9b677bae6d9deeb9b677bae6d9deeb9b677bae6d9deeb9b677bae6d9deeb9b677b),packedWord(19,29,288230376810517976,0x25e0fbdd2f07dee9783ef74bc1f7ba5e0fbdd2f07dee9fb139acfd89cd67ec4e6b781e78bbc0f3c5de079e2ec9c96cf64e4b67b2725b3cbc1f7ba5e0fbdd2f07dee),packedWord(19,29,288230376810517977,0x25e0fbdd2f07dee9783ef74bc1f7ba5e0fbdd2f07dee9fb139acfd89cd67ec4e6b781e78bbc0f3c5de079e2ec9c96cf64e4b67b2725b3cbc1f7ba5e0fbdd2f07dee)⟩,⟨packedWord(19,34,288230423864894714,0x31806b960c601ae5831806b961a9a60d396a69834e5a9a60d39ac878805ab21e2016ac878805be923001dfa48c0077e923001d000000000000000000000000000dd61a2a0375868a80dd61a2a),packedWord(19,36,288230433988782195,0xc1ae0a050c1ae0a050c1ae0a050c1ae0a050c1ae0a050c1ae0a050c1ae0a050c1ae0a050c1ae0a050c1ae0a050c1ae0a050c1ae0a05063410087d63410087d63410087dc1ae0a050c1ae0a050c1ae0a050),packedWord(19,35,288230428441320445,0x206803d53c0d007aa781a00f54f37137596e6e26eb2dcdc4dd65bb82c5324f7058a649ee0b14c93ebfde1772d7fbc2ee5aff785dc8432ebef90865d7df210cbafbe4c63ba6ded8c774dbdb18ee9b7b),packedWord(19,35,288230428441320446,0x206803d53c0d007aa781a00f54f37137596e6e26eb2dcdc4dd65bb82c5324f7058a649ee0b14c93ebfde1772d7fbc2ee5aff785dc8432ebef90865d7df210cbafbe4c63ba6ded8c774dbdb18ee9b7b)⟩,⟨packedWord(19,19,288231475662889226,0x1b6a5365b56cb6ad96d5a1d8343b068760aacf5559eaab3d0000000000000036d4a6da94db529b6a536d4a6da94),packedWord(19,17,288231475663239051,0x61e030835841ac20d5d3c2e9e174f098734c39a61cc00000000000030f018780c3c061e030f018780),packedWord(19,18,288231475663126820,0x33cd2cd69b35a6cd69b1584c56131584a15e28578a15e00000000000000cf34b3cd2cf34b3cd2cf34b3cd2),packedWord(19,18,288231475663126821,0x33cd2cd69b35a6cd69b1584c56131584a15e28578a15e00000000000000cf34b3cd2cf34b3cd2cf34b3cd2)⟩,⟨packedWord(19,0,288230376151711744,0x0),packedWord(19,0,288230376151711744,0x0),packedWord(19,0,288230376151711744,0x0),packedWord(19,0,288230376151711744,0x0)⟩,⟨packedWord(19,27,288231475563006978,0x17d6d872f3ed36de7da6dbcfb4db6957b62d2af6c5a55ed890ac37521586ea42b0dd000000000000000000002fb82ca5f70594bee0b297daae9afb55d35f6aba6),packedWord(19,24,288231475650765216,0xbeee02bdbcc7bdbcc7bdbcc7b652e7b652e7b652e7950f6a950f6a950f6a000000000000000000bf661dbf661dbf661dbf661dbf661dbf661d),packedWord(19,26,288231475626331793,0x2319a4f8b7c3fa2df0fe8b7c3fa1663408598d021663406bc9539af254e6bc953800000000000000000008c9f862327e188c9f8623251218c94486325121),packedWord(19,26,288231475626331794,0x2319a4f8b7c3fa2df0fe8b7c3fa1663408598d021663406bc9539af254e6bc953800000000000000000008c9f862327e188c9f8623251218c94486325121)⟩⟩,⟨packedWord(19,24,288233595896593250,0xab4639a972d7a972d7a972d7a1d345a1d345a1d345823791823791823791000000000000000000ab4639ab4639ab4639ab4639ab4639ab4639),packedWord(19,22,288233595907013038,0x297eeba43b5a90ed6a43b5a73b639ced8e73b637e6f21f9bc87e6f200000000000000000a5fbae97eeba5fbae97eeba5fbae97eeb),packedWord(19,23,288233595903250502,0x151822a9bde0d37bc1a6f7833efe767dfcecfbf9d806c8f00d91e01b23800000000000000002a304554608aa8c11551822aa304554608a),packedWord(19,23,288233595903250503,0x151822a9bde0d37bc1a6f7833efe767dfcecfbf9d806c8f00d91e01b23800000000000000002a304554608aa8c11551822aa304554608a)⟩,⟨packedWord(19,0,288230376151711744,0x0),packedWord(19,0,288230376151711744,0x0),packedWord(19,0,288230376151711744,0x0),packedWord(19,0,288230376151711744,0x0)⟩,⟨⟨packedWord(19,0,288230376151711744,0x0),packedWord(19,0,288230376151711744,0x0),packedWord(19,0,288230376151711744,0x0),packedWord(19,0,288230376151711744,0x0)⟩,⟨packedWord(19,0,288230376151711744,0x0),packedWord(19,0,288230376151711744,0x0),packedWord(19,0,288230376151711744,0x0),packedWord(19,0,288230376151711744,0x0)⟩,packedWord(19,0,288230376151711744,0x0),packedWord(19,0,288230376151711744,0x0)⟩⟩,none⟩
theorem q194xLeafValid : q194xLeaf.Valid 19 := ⟨⟨⟨q194xRead2Ok,q194xRead4Ok⟩,⟨q194xRead5Ok,q194xRead6Ok⟩,⟨q194xRead7Ok,q194xRead8Ok⟩,⟨q194xRead9Ok,q194xRead11Ok⟩,⟨⟨q194xRead12Ok,⟨q194xRead13Ok,q194xRead14Ok⟩⟩,⟨q194xRead16Ok,⟨q194xRead18Ok,q194xRead19Ok⟩⟩⟩,⟨q194xRead20Ok,q194xRead22Ok⟩,⟨q194xRead23Ok,q194xRead25Ok⟩⟩,⟨⟨q194xRead27Ok,(by intro t ht; cases ht)⟩,⟨⟨q194xRead29Ok,q194xRead31Ok⟩,⟨q194xRead33Ok,q194xRead34Ok⟩,q194xRead35Ok,q194xRead36Ok⟩⟩,(by intro t ht; cases ht)⟩
theorem q194xCheck : Wide.tiny q194xLeaf 19 pMiddleTwo .long q194xInput = true := by decide +kernel
theorem q194xDone  : Solved pMiddleTwo .long 1 19 q194xInput := Wide.tiny_correct q194xLeafValid q194xCheck
end FreeOrder.FullInfo.Packed.GenTwoLong
