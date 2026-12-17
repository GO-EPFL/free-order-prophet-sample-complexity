import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page33
import FreeOrder.FullInfo.AuxGrid.Page45
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.HighGrid.Tile64512
import FreeOrder.FullInfo.HighGrid.Tile67072
import FreeOrder.FullInfo.HighGrid.Tile73216
import FreeOrder.FullInfo.HighGrid.Tile79360
import FreeOrder.FullInfo.HighGrid.Tile85504
import FreeOrder.FullInfo.HighGrid.Tile91648
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.PriceGrid.Page04
import FreeOrder.FullInfo.PriceGrid.Page07
import FreeOrder.FullInfo.PriceGrid.Page10
import FreeOrder.FullInfo.PriceGrid.Page13
import FreeOrder.FullInfo.PriceGrid.Page16
import FreeOrder.FullInfo.PriceGrid.Page19
import FreeOrder.FullInfo.PriceGrid.Page22
import FreeOrder.FullInfo.PriceGrid.Page25
import FreeOrder.FullInfo.PriceGrid.Page28
import FreeOrder.FullInfo.PriceGrid.Page31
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
import FreeOrder.FullInfo.MiddleFour
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenFourLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q443xRead1 : Source := (((Grid.page67584.discount.append 512 Grid.page73728.discount).append 1024 (Grid.page79872.discount.append 512 Grid.page86016.discount)).append 2048 Grid.page92160.discount)
private theorem q443xRead1Ok : q443xRead1.Valid 2560 Sample.v := (((Grid.verified67584.1.append Grid.verified73728.1).append (Grid.verified79872.1.append Grid.verified86016.1)).append Grid.verified92160.1)
private def q443xRead2 : Source := (q443xRead1.block 10 0x800060004000200000008000600040002000000)
private theorem q443xRead2Ok : q443xRead2.Valid 10 Sample.v := (q443xRead1Ok.block (m:=10) (code:=0x800060004000200000008000600040002000000) (by decide +kernel))
private def q443xRead3 : Source := (((Grid.page73728.discount.append 512 Grid.page79872.discount).append 1024 (Grid.page86016.discount.append 512 Grid.page92160.discount)).append 2048 Grid.page98304.discount)
private theorem q443xRead3Ok : q443xRead3.Valid 2560 Sample.v := (((Grid.verified73728.1.append Grid.verified79872.1).append (Grid.verified86016.1.append Grid.verified92160.1)).append Grid.verified98304.1)
private def q443xRead4 : Source := (q443xRead3.block 10 0x800060004000200000008000600040002000000)
private theorem q443xRead4Ok : q443xRead4.Valid 10 Sample.v := (q443xRead3Ok.block (m:=10) (code:=0x800060004000200000008000600040002000000) (by decide +kernel))
private def q443xRead5 : Source := (Grid.page0.discount.pull 10 0x7c3e1f0f87c3e1f0f87c3e)
private theorem q443xRead5Ok : q443xRead5.Valid 10 Sample.v :=
  (Grid.verified0.1.pullFull 10 0x7c3e1f0f87c3e1f0f87c3e)
private def q443xRead6 : Source := (Grid.page0.discount.pull 10 0x7e3f1f8fc7e3f1f8fc7e3f)
private theorem q443xRead6Ok : q443xRead6.Valid 10 Sample.v :=
  (Grid.verified0.1.pullFull 10 0x7e3f1f8fc7e3f1f8fc7e3f)
private def q443xRead7 : Source := (Grid.page6144.discount.pull 10 0x2b95cae572b95cae572b95c)
private theorem q443xRead7Ok : q443xRead7.Valid 10 Sample.v :=
  (Grid.verified6144.1.pullFull 10 0x2b95cae572b95cae572b95c)
private def q443xRead8 : Source := (Grid.page6144.discount.pull 10 0x2bb5daed76bb5daed76bb5d)
private theorem q443xRead8Ok : q443xRead8.Valid 10 Sample.v :=
  (Grid.verified6144.1.pullFull 10 0x2bb5daed76bb5daed76bb5d)
private def q443xRead9 : Source := (((Grid.page2560.discount.append 512 Grid.page8704.discount).append 1024 (Grid.page14848.discount.append 512 Grid.page20992.discount)).append 2048 (Grid.page27136.discount.append 512 Grid.page0.discount))
private theorem q443xRead9Ok : q443xRead9.Valid 3072 Sample.v := (((Grid.verified2560.1.append Grid.verified8704.1).append (Grid.verified14848.1.append Grid.verified20992.1)).append (Grid.verified27136.1.append Grid.verified0.1))
private def q443xRead10 : Source := (q443xRead9.block 10 0xb5c0b5c0b5c0b5c0b5c09590759055903590159)
private theorem q443xRead10Ok : q443xRead10.Valid 10 Sample.v := (q443xRead9Ok.block (m:=10) (code:=0xb5c0b5c0b5c0b5c0b5c09590759055903590159) (by decide +kernel))
private def q443xRead11 : Source := ((((Grid.page38912.discount.append 512 Grid.page45056.discount).append 1024 (Grid.page51200.discount.append 512 Grid.page57344.discount)).append 2048 ((Grid.page63488.discount.append 512 Grid.page27136.discount).append 1024 (Grid.page33280.discount.append 512 Grid.page39424.discount))).append 4096 (Grid.page45568.discount.append 512 Grid.page51712.discount))
private theorem q443xRead11Ok : q443xRead11.Valid 5120 Sample.v := ((((Grid.verified38912.1.append Grid.verified45056.1).append (Grid.verified51200.1.append Grid.verified57344.1)).append ((Grid.verified63488.1.append Grid.verified27136.1).append (Grid.verified33280.1.append Grid.verified39424.1))).append (Grid.verified45568.1.append Grid.verified51712.1))
private def q443xRead12 : Source := (q443xRead11.block 10 0x138811880f880d880b8808880688048802880088)
private theorem q443xRead12Ok : q443xRead12.Valid 10 Sample.v := (q443xRead11Ok.block (m:=10) (code:=0x138811880f880d880b8808880688048802880088) (by decide +kernel))
private def q443xRead13 : Source := ((Grid.aux34560.phi.pull 5 0x773b9dcee77).append 5 (Grid.aux46080.phi.pull 5 0x773b9dcee77))
private theorem q443xRead13Ok : q443xRead13.Valid 10 Sample.phi :=
  ((Grid.certified34560.phi.short 5 0x773b9dcee77 (by decide +kernel)).append (Grid.certified46080.phi.short 5 0x773b9dcee77 (by decide +kernel)))
private def q443xRead14 : Source := ((Grid.aux34560.dphi.pull 5 0x773b9dcee77).append 5 (Grid.aux46080.dphi.pull 5 0x773b9dcee77))
private theorem q443xRead14Ok : q443xRead14.Valid 10 Sample.dphi :=
  ((Grid.certified34560.dphi.short 5 0x773b9dcee77 (by decide +kernel)).append (Grid.certified46080.dphi.short 5 0x773b9dcee77 (by decide +kernel)))
private def q443xRead15 : Source := ((Grid.aux34560.dphi.pull 5 0x783c1e0f078).append 5 (Grid.aux46080.dphi.pull 5 0x783c1e0f078))
private theorem q443xRead15Ok : q443xRead15.Valid 10 Sample.dphi :=
  ((Grid.certified34560.dphi.short 5 0x783c1e0f078 (by decide +kernel)).append (Grid.certified46080.dphi.short 5 0x783c1e0f078 (by decide +kernel)))
private def q443xRead16 : Source := (((Grid.aux64512.phi.append 256 Grid.aux67072.phi).append 512 (Grid.aux73216.phi.append 256 Grid.aux79360.phi)).append 1024 (Grid.aux85504.phi.append 256 Grid.aux91648.phi))
private theorem q443xRead16Ok : q443xRead16.Valid 1536 Sample.phi := (((Grid.certified64512.phi.append Grid.certified67072.phi).append (Grid.certified73216.phi.append Grid.certified79360.phi)).append (Grid.certified85504.phi.append Grid.certified91648.phi))
private def q443xRead17 : Source := (q443xRead16.block 10 0x5a404a403a402a401a400a600a600a600a600a6)
private theorem q443xRead17Ok : q443xRead17.Valid 10 Sample.phi := (q443xRead16Ok.block (m:=10) (code:=0x5a404a403a402a401a400a600a600a600a600a6) (by decide +kernel))
private def q443xRead18 : Source := (((Grid.aux64512.dphi.append 256 Grid.aux67072.dphi).append 512 (Grid.aux73216.dphi.append 256 Grid.aux79360.dphi)).append 1024 (Grid.aux85504.dphi.append 256 Grid.aux91648.dphi))
private theorem q443xRead18Ok : q443xRead18.Valid 1536 Sample.dphi := (((Grid.certified64512.dphi.append Grid.certified67072.dphi).append (Grid.certified73216.dphi.append Grid.certified79360.dphi)).append (Grid.certified85504.dphi.append Grid.certified91648.dphi))
private def q443xRead19 : Source := (q443xRead18.block 10 0x5a404a403a402a401a400a600a600a600a600a6)
private theorem q443xRead19Ok : q443xRead19.Valid 10 Sample.dphi := (q443xRead18Ok.block (m:=10) (code:=0x5a404a403a402a401a400a600a600a600a600a6) (by decide +kernel))
private def q443xRead20 : Source := (q443xRead18.block 10 0x5a504a503a502a501a500a700a700a700a700a7)
private theorem q443xRead20Ok : q443xRead20.Valid 10 Sample.dphi := (q443xRead18Ok.block (m:=10) (code:=0x5a504a503a502a501a500a700a700a700a700a7) (by decide +kernel))
private def q443xRead21 : Source := ((Grid.aux34560.sinc.pull 5 0x773b9dcee77).append 5 (Grid.aux46080.sinc.pull 5 0x773b9dcee77))
private theorem q443xRead21Ok : q443xRead21.Valid 10 Sample.sinc :=
  ((Grid.certified34560.sinc.short 5 0x773b9dcee77 (by decide +kernel)).append (Grid.certified46080.sinc.short 5 0x773b9dcee77 (by decide +kernel)))
private def q443xRead22 : Source := (((Grid.aux64512.sinc.append 256 Grid.aux67072.sinc).append 512 (Grid.aux73216.sinc.append 256 Grid.aux79360.sinc)).append 1024 (Grid.aux85504.sinc.append 256 Grid.aux91648.sinc))
private theorem q443xRead22Ok : q443xRead22.Valid 1536 Sample.sinc := (((Grid.certified64512.sinc.append Grid.certified67072.sinc).append (Grid.certified73216.sinc.append Grid.certified79360.sinc)).append (Grid.certified85504.sinc.append Grid.certified91648.sinc))
private def q443xRead23 : Source := (q443xRead22.block 10 0x5a504a503a502a501a500a700a700a700a700a7)
private theorem q443xRead23Ok : q443xRead23.Valid 10 Sample.sinc := (q443xRead22Ok.block (m:=10) (code:=0x5a504a503a502a501a500a700a700a700a700a7) (by decide +kernel))
private def q443xRead24 : Source := ((Grid.aux34560.th.pull 5 0x773b9dcee77).append 5 (Grid.aux46080.th.pull 5 0x773b9dcee77))
private theorem q443xRead24Ok : q443xRead24.Valid 10 Sample.th :=
  ((Grid.certified34560.th.short 5 0x773b9dcee77 (by decide +kernel)).append (Grid.certified46080.th.short 5 0x773b9dcee77 (by decide +kernel)))
private def q443xRead25 : Source := (((Grid.aux64512.th.append 256 Grid.aux67072.th).append 512 (Grid.aux73216.th.append 256 Grid.aux79360.th)).append 1024 (Grid.aux85504.th.append 256 Grid.aux91648.th))
private theorem q443xRead25Ok : q443xRead25.Valid 1536 Sample.th := (((Grid.certified64512.th.append Grid.certified67072.th).append (Grid.certified73216.th.append Grid.certified79360.th)).append (Grid.certified85504.th.append Grid.certified91648.th))
private def q443xRead26 : Source := (q443xRead25.block 10 0x5a504a503a502a501a500a700a700a700a700a7)
private theorem q443xRead26Ok : q443xRead26.Valid 10 Sample.th := (q443xRead25Ok.block (m:=10) (code:=0x5a504a503a502a501a500a700a700a700a700a7) (by decide +kernel))
private def q443xRead27 : Source := (((Grid.page70656.discount.append 512 Grid.page76800.discount).append 1024 (Grid.page82944.discount.append 512 Grid.page89088.discount)).append 2048 Grid.page95232.discount)
private theorem q443xRead27Ok : q443xRead27.Valid 2560 Sample.v := (((Grid.verified70656.1.append Grid.verified76800.1).append (Grid.verified82944.1.append Grid.verified89088.1)).append Grid.verified95232.1)
private def q443xRead28 : Source := (q443xRead27.block 10 0x800060004000200000008000600040002000000)
private theorem q443xRead28Ok : q443xRead28.Valid 10 Sample.v := (q443xRead27Ok.block (m:=10) (code:=0x800060004000200000008000600040002000000) (by decide +kernel))
private def q443xRead29 : Source := (((Grid.page67584.price.append 512 Grid.page73728.price).append 1024 (Grid.page79872.price.append 512 Grid.page86016.price)).append 2048 Grid.page92160.price)
private theorem q443xRead29Ok : q443xRead29.Valid 2560 Sample.U := (((Grid.verified67584.2.append Grid.verified73728.2).append (Grid.verified79872.2.append Grid.verified86016.2)).append Grid.verified92160.2)
private def q443xRead30 : Source := (q443xRead29.block 10 0x800060004000200000008000600040002000000)
private theorem q443xRead30Ok : q443xRead30.Valid 10 Sample.U := (q443xRead29Ok.block (m:=10) (code:=0x800060004000200000008000600040002000000) (by decide +kernel))
private def q443xRead31 : Source := (((Grid.page73728.price.append 512 Grid.page79872.price).append 1024 (Grid.page86016.price.append 512 Grid.page92160.price)).append 2048 Grid.page98304.price)
private theorem q443xRead31Ok : q443xRead31.Valid 2560 Sample.U := (((Grid.verified73728.2.append Grid.verified79872.2).append (Grid.verified86016.2.append Grid.verified92160.2)).append Grid.verified98304.2)
private def q443xRead32 : Source := (q443xRead31.block 10 0x801060104010201000108010601040102010001)
private theorem q443xRead32Ok : q443xRead32.Valid 10 Sample.U := (q443xRead31Ok.block (m:=10) (code:=0x801060104010201000108010601040102010001) (by decide +kernel))
private def q443xRead33 : Source := (((Grid.page70656.price.append 512 Grid.page76800.price).append 1024 (Grid.page82944.price.append 512 Grid.page89088.price)).append 2048 Grid.page95232.price)
private theorem q443xRead33Ok : q443xRead33.Valid 2560 Sample.U := (((Grid.verified70656.2.append Grid.verified76800.2).append (Grid.verified82944.2.append Grid.verified89088.2)).append Grid.verified95232.2)
private def q443xRead34 : Source := (q443xRead33.block 10 0x800060004000200000008000600040002000000)
private theorem q443xRead34Ok : q443xRead34.Valid 10 Sample.U := (q443xRead33Ok.block (m:=10) (code:=0x800060004000200000008000600040002000000) (by decide +kernel))
private def q443xRead35 : Source := (q443xRead33.block 10 0x801060104010201000108010601040102010001)
private theorem q443xRead35Ok : q443xRead35.Valid 10 Sample.U := (q443xRead33Ok.block (m:=10) (code:=0x801060104010201000108010601040102010001) (by decide +kernel))
private def q443xRead36 : Source := (Grid.page0.discount.pull 10 0x3afd7ebf5fafd7ebf5fafd7)
private theorem q443xRead36Ok : q443xRead36.Valid 10 Sample.v :=
  (Grid.verified0.1.pullFull 10 0x3afd7ebf5fafd7ebf5fafd7)
private def q443xRead37 : Source := (Grid.page0.discount.pull 10 0xc06030180c06030180c060)
private theorem q443xRead37Ok : q443xRead37.Valid 10 Sample.v :=
  (Grid.verified0.1.pullFull 10 0xc06030180c06030180c060)
def q443xInput : Cubes := ⟨⟨⟨packedWord(10,43,288248518093570048,0x3000000000048000000000600000000006000000000000000000006000000000090000000000c0000000000c00000000000000000000),true⟩,⟨packedWord(10,43,288250167361011712,0x3000000000048000000000600000000006000000000000000000006000000000090000000000c0000000000c00000000000000000000),true⟩⟩,⟨⟨packedWord(10,0,288230409137060577,0x0),true⟩,⟨packedWord(10,0,288230422331200111,0x0),true⟩⟩,⟨⟨packedWord(10,47,288540687538847744,0x2edf000000005dbe00000000bb7c0000000176f800000002edf0000000000000000000000000000000000000000000000000000000000000000000),true⟩,⟨packedWord(10,49,288643758164017152,0x2edf00000000176f800000000bb7c000000005dbe000000002edf0000000000000000000000000000000000000000000000000000000000000000000000),true⟩⟩,⟨⟨packedWord(10,0,288231200785432576,0x0),true⟩,⟨packedWord(10,0,288231475663339520,0x0),true⟩⟩⟩
def q443xLeaf : LeafData := ⟨⟨⟨q443xRead2,q443xRead4⟩,⟨⟨packedWord(10,0,288230392794710016,0x0),true⟩,⟨q443xRead5,q443xRead6⟩⟩,⟨⟨packedWord(10,0,288232118834692096,0x0),true⟩,⟨q443xRead7,q443xRead8⟩⟩,⟨packedWord(10,0,288256554999991893,0x0),packedWord(10,0,288267026539304589,0x0)⟩,⟨q443xRead10,q443xRead12⟩,⟨⟨q443xRead13,⟨q443xRead14,q443xRead15⟩⟩,⟨q443xRead17,⟨q443xRead19,q443xRead20⟩⟩⟩,⟨q443xRead21,q443xRead23⟩,⟨q443xRead24,q443xRead26⟩,⟨⟨packedWord(10,21,288231475663339520,0x12000c5007bc04dacf0c14000000000000000380023c01684),packedWord(10,43,288231475664974702,0x2b3194b5767d663296aecfacc652d5d9f598ca5abb3eb3194b57678000000000000003b86e220009cfbea44018fa5f4f6851c05268f0)⟩,⟨packedWord(10,43,288242224868862730,0xd1216abe599a242d57cb334485aaf9666890b55f2ccd1216abe5993456f827ac24ebb96ecdc3b8dc7ffef8000000000052e958cfbd1),packedWord(10,45,288248785046600655,0x212e4e54ce870971070bf0a84b554ca2d24253892bb862119cf3868ae00cffa7f0c00067b9be642803161ae23cc000000000010968f8730a4)⟩,⟨packedWord(10,31,288230377623283965,0x64a66d81b1b48965820e615007c03756998dd1ad331ba35a663746b4cc6e8d6998dd1),packedWord(10,30,288230379076187855,0x39e5f336e797ccdb9e5f336e797ccdb9e5f336)⟩,⟨packedWord(10,40,288230376151711744,0xfc2185c19cfc22704360fc34d8934dfda9efed690000000000),true⟩,⟨packedWord(10,41,288237701546264633,0x2f3fac60dbd331138db0174c6b98ee52748e0576b89ae7f5487c000000000000000000000000000000000000000000000000000),true⟩⟩⟩,⟨⟨q443xRead28,none⟩,⟨⟨q443xRead30,q443xRead32⟩,⟨q443xRead34,q443xRead35⟩,q443xRead36,q443xRead37,⟨packedWord(10,15,288231475663339561,0x91063039be0a0000001220c60737c140),packedWord(10,17,288231475663339708,0x28706ef102be48dc0000014383778815f246e)⟩,⟨packedWord(10,24,288233595896593250,0xab4639a972d7a1d345823791000000ab4639a972d7a1d345823791000000),packedWord(10,24,288233595898478960,0xab4647a972e4a1d35182379b000000ab4647a972e4a1d35182379b000000)⟩,⟨packedWord(10,22,288233595905127318,0xa5fba290ed39ced81f9bc500000297ee8a43b4e73b607e6f1400000),packedWord(10,22,288233595907013038,0xa5fbae90ed69ced8df9bc800000297eeba43b5a73b637e6f2000000)⟩⟩,⟨⟨packedWord(10,31,288230377623283965,0x64a66d81b1b48965820e615007c03756998dd1ad331ba35a663746b4cc6e8d6998dd1),packedWord(10,30,288230379076187855,0x39e5f336e797ccdb9e5f336e797ccdb9e5f336),packedWord(10,31,288230378109641904,0x56ffa3d16d0028e47f4369cca45181526fcd56a4df9aad49bf355a937e6ab526fcd56),packedWord(10,31,288230378109641905,0x56ffa3d16d0028e47f4369cca45181526fcd56a4df9aad49bf355a937e6ab526fcd56)⟩,⟨packedWord(10,35,288230423109208797,0xbf92a90133698539ea677c3d91e2264ebb4503b23488a0764691140ec8d22281d91a44503b2348),packedWord(10,35,288230465695325338,0x63181a3a8c630347518c6068ea318c0d1d463181a3a8),packedWord(10,35,288230437759180745,0xa1159c702a1e657f2846ea306572fdf33fd94f9055ab29f20ab5653e4156aca7c82ad594f9055a),packedWord(10,35,288230437759180746,0xa1159c702a1e657f2846ea306572fdf33fd94f9055ab29f20ab5653e4156aca7c82ad594f9055a)⟩,⟨packedWord(10,19,288231475662889226,0x36d4a6cb6ad0ec1559e800006da94d96d5a1d82ab3d00000),packedWord(10,17,288231475663239051,0x30f01841aba784c39800018780c20d5d3c261cc0000),packedWord(10,18,288231475663126820,0xcf34b35a6c56128578000033cd2cd69b1584a15e00000),packedWord(10,18,288231475663126821,0xcf34b35a6c56128578000033cd2cd69b1584a15e00000)⟩,⟨packedWord(10,0,288230376151711744,0x0),packedWord(10,0,288230376151711744,0x0),packedWord(10,0,288230376151711744,0x0),packedWord(10,0,288230376151711744,0x0)⟩,⟨packedWord(10,26,288231475622276644,0x9c1c04e69b29d936aaf9d9fb070000002717f399b7241a5d219984a016cc409a1),packedWord(10,23,288231475657043961,0x2fe9e95efedeb691572a84f8000005fe2d5be85f571e6ca7fca597f3a1),packedWord(10,24,288231475646977165,0xf87c74f673bcebe66dbef14d000000f90b88f7b23cf0cfc3d1f2df47a79f),packedWord(10,24,288231475646977166,0xf87c74f673bcebe66dbef14d000000f90b88f7b23cf0cfc3d1f2df47a79f)⟩⟩,⟨packedWord(10,24,288233595896593250,0xab4639a972d7a1d345823791000000ab4639a972d7a1d345823791000000),packedWord(10,22,288233595907013038,0xa5fbae90ed69ced8df9bc800000297eeba43b5a73b637e6f2000000),packedWord(10,23,288233595903250502,0x2a3045537bc19f7f3b00d91c0000054608aa6f7833efe7601b23800000),packedWord(10,23,288233595903250503,0x2a3045537bc19f7f3b00d91c0000054608aa6f7833efe7601b23800000)⟩,⟨packedWord(10,0,288230376151711744,0x0),packedWord(10,0,288230376151711744,0x0),packedWord(10,0,288230376151711744,0x0),packedWord(10,0,288230376151711744,0x0)⟩,⟨⟨packedWord(10,0,288256554999991893,0x0),packedWord(10,0,288267026539304589,0x0),packedWord(10,0,288230376151711744,0x0),packedWord(10,0,288230376151711744,0x0)⟩,⟨packedWord(10,0,288230376151711744,0x0),packedWord(10,0,288230376151711744,0x0),packedWord(10,0,288230376151711744,0x0),packedWord(10,0,288230376151711744,0x0)⟩,packedWord(10,0,288230376151711744,0x0),packedWord(10,0,288230376151711744,0x0)⟩⟩,none⟩
theorem q443xLeafValid : q443xLeaf.Valid 10 := ⟨⟨⟨q443xRead2Ok,q443xRead4Ok⟩,⟨q443xRead5Ok,q443xRead6Ok⟩,⟨q443xRead7Ok,q443xRead8Ok⟩,⟨q443xRead10Ok,q443xRead12Ok⟩,⟨⟨q443xRead13Ok,⟨q443xRead14Ok,q443xRead15Ok⟩⟩,⟨q443xRead17Ok,⟨q443xRead19Ok,q443xRead20Ok⟩⟩⟩,⟨q443xRead21Ok,q443xRead23Ok⟩,⟨q443xRead24Ok,q443xRead26Ok⟩⟩,⟨⟨q443xRead28Ok,(by intro t ht; cases ht)⟩,⟨⟨q443xRead30Ok,q443xRead32Ok⟩,⟨q443xRead34Ok,q443xRead35Ok⟩,q443xRead36Ok,q443xRead37Ok⟩⟩,(by intro t ht; cases ht)⟩
theorem q443xCheck : Wide.crossing q443xLeaf 10 pMiddleFour .long q443xInput = true := by decide +kernel
theorem q443xDone  : Solved pMiddleFour .long 1 10 q443xInput := Wide.crossing_correct q443xLeafValid q443xCheck
end FreeOrder.FullInfo.Packed.GenFourLong
