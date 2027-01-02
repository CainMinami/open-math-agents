import OMAReductions.R_oeis_a380414_R2_H3_R1_H4_R1

-- Prime power and totient verification adapted from the sibling proof oeis-a380414.R2.H2.
namespace PrimeTablesJ
open OMA.S_oeis_a380414
private def pp0 : List ℕ := [2,3,4,5,7,8,9,11,13,16,17,19,23,25,27]
private def pp15 : List ℕ := [29,31,32,37,41,43,47,49,53,59,61,64,67,71,73]
private def pp30 : List ℕ := [79,81,83,89,97,101,103,107,109,113,121,125,127,128,131]
private def pp45 : List ℕ := [137,139,149,151,157,163,167,169,173,179,181,191,193,197,199]
private def pp60 : List ℕ := [211,223,227,229,233,239,241,243,251,256,257,263,269,271,277]
private def pp75 : List ℕ := [281,283,289,293,307,311,313,317,331,337,343]
private def pp86 : List ℕ := [347,349,353,359,361,367,373,379,383,389,397,401,409,419,421]
private def pp101 : List ℕ := [431,433,439,443,449,457,461,463,467,479,487,491,499,503,509]
private def pp116 : List ℕ := [512,521,523,529,541,547,557,563,569,571,577,587,593,599,601]
private def pp131 : List ℕ := [607,613,617,619,625,631,641,643,647,653,659,661,673,677,683]
private def pp146 : List ℕ := [691,701,709,719,727,729,733,739,743,751,757,761,769,773,787]
private def pp161 : List ℕ := [797,809,811,821,823,827,829,839,841,853,857,859,863,877,881]
private def pp176 : List ℕ := [883,887,907,911,919,929,937,941,947,953,961,967,971,977,983]
private def pp191 : List ℕ := [991,997,1009,1013,1019,1021,1024,1031,1033,1039,1049,1051,1061,1063,1069]
private def pp206 : List ℕ := [1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187]
private def pp221 : List ℕ := [1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291]
private def pp236 : List ℕ := [1297,1301,1303,1307,1319,1321,1327,1331,1361,1367,1369,1373,1381,1399,1409]
private def pp251 : List ℕ := [1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493]
private def pp266 : List ℕ := [1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607]
private def pp281 : List ℕ := [1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1681,1693,1697,1699,1709]
private def pp296 : List ℕ := [1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831]
private def pp311 : List ℕ := [1847,1849,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949]
private def pp326 : List ℕ := [1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2048,2053]
private def pp341 : List ℕ := [2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153]
private def pp356 : List ℕ := [2161,2179,2187,2197,2203,2207,2209,2213,2221,2237,2239,2243,2251,2267,2269]
private def pp371 : List ℕ := [2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377]
private def pp386 : List ℕ := [2381,2383,2389,2393,2399,2401,2411,2417,2423,2437,2441,2447,2459,2467,2473]
private def pp401 : List ℕ := [2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621]
private def pp416 : List ℕ := [2633,2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713]
private def pp431 : List ℕ := [2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2809,2819]
private def pp446 : List ℕ := [2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,2927,2939,2953]
private def pp461 : List ℕ := [2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067,3079]
private def pp476 : List ℕ := [3083,3089,3109,3119,3121,3125,3137,3163,3167,3169,3181,3187,3191,3203,3209]
private def pp491 : List ℕ := [3217,3221,3229,3251,3253,3257,3259,3271,3299,3301,3307,3313,3319,3323,3329]
private def pp506 : List ℕ := [3331,3343,3347,3359,3361,3371,3373,3389,3391,3407,3413,3433,3449,3457,3461]
private def pp521 : List ℕ := [3463,3467,3469,3481,3491,3499,3511,3517,3527,3529,3533,3539,3541,3547,3557]
private def pp536 : List ℕ := [3559,3571,3581,3583,3593,3607,3613,3617,3623,3631,3637,3643,3659,3671,3673]
private def pp551 : List ℕ := [3677,3691,3697,3701,3709,3719,3721,3727,3733,3739,3761,3767,3769,3779,3793]
private def pp566 : List ℕ := [3797,3803,3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,3917]
private def pp581 : List ℕ := [3919,3923,3929,3931,3943,3947,3967,3989,4001,4003,4007,4013,4019,4021,4027]
private def pp596 : List ℕ := [4049,4051,4057,4073,4079,4091,4093,4096,4099,4111,4127,4129,4133,4139,4153]
private def pp611 : List ℕ := [4157,4159,4177,4201,4211,4217,4219,4229,4231,4241,4243,4253,4259,4261,4271]
private def pp626 : List ℕ := [4273,4283,4289,4297,4327,4337,4339,4349,4357,4363,4373,4391,4397,4409,4421]
private def pp641 : List ℕ := [4423,4441,4447,4451,4457,4463,4481,4483,4489,4493,4507,4513,4517,4519,4523]
private def pp656 : List ℕ := [4547,4549,4561,4567,4583,4591,4597,4603,4621,4637,4639,4643,4649,4651,4657]
private def pp671 : List ℕ := [4663,4673,4679,4691,4703,4721,4723,4729,4733,4751,4759,4783,4787,4789,4793]
private def pp686 : List ℕ := [4799,4801,4813,4817,4831,4861,4871,4877,4889,4903,4909,4913,4919,4931,4933]
private def pp701 : List ℕ := [4937,4943,4951,4957,4967,4969,4973,4987,4993,4999,5003,5009,5011,5021,5023]
private def pp716 : List ℕ := [5039,5041,5051,5059,5077,5081,5087,5099,5101,5107,5113,5119,5147,5153,5167]
private def pp731 : List ℕ := [5171,5179,5189,5197,5209,5227,5231,5233,5237,5261,5273,5279,5281,5297,5303]
private def pp746 : List ℕ := [5309,5323,5329,5333,5347,5351,5381,5387,5393,5399,5407,5413,5417,5419,5431]
private def pp761 : List ℕ := [5437,5441,5443,5449,5471,5477,5479,5483,5501,5503,5507,5519,5521,5527,5531]
private def pp776 : List ℕ := [5557,5563,5569,5573,5581,5591,5623,5639,5641,5647,5651,5653,5657,5659,5669]
private def pp791 : List ℕ := [5683,5689,5693,5701,5711,5717,5737,5741,5743,5749,5779,5783,5791,5801,5807]
private def pp806 : List ℕ := [5813,5821,5827,5839,5843,5849,5851,5857,5861,5867,5869,5879,5881,5897,5903]
private def pp821 : List ℕ := [5923,5927,5939,5953,5981,5987,6007,6011,6029,6037,6043,6047,6053,6067,6073]
private def pp836 : List ℕ := [6079,6089,6091,6101,6113,6121,6131,6133,6143,6151,6163,6173,6197,6199,6203]
private def pp851 : List ℕ := [6211,6217,6221,6229,6241,6247,6257,6263,6269,6271,6277,6287,6299,6301,6311]
private def pp866 : List ℕ := [6317,6323,6329,6337,6343,6353,6359,6361,6367,6373,6379,6389,6397,6421,6427]
private def pp881 : List ℕ := [6449,6451,6469,6473,6481,6491,6521,6529,6547,6551,6553,6561,6563,6569,6571]
private def pp896 : List ℕ := [6577,6581,6599,6607,6619,6637,6653,6659,6661,6673,6679,6689,6691,6701,6703]
private def pp911 : List ℕ := [6709,6719,6733,6737,6761,6763,6779,6781,6791,6793,6803,6823,6827,6829,6833]
private def pp926 : List ℕ := [6841,6857,6859,6863,6869,6871,6883,6889,6899,6907,6911,6917,6947,6949,6959]
private def pp941 : List ℕ := [6961,6967,6971,6977,6983,6991,6997,7001,7013,7019,7027,7039,7043,7057,7069]
private def pp956 : List ℕ := [7079,7103,7109,7121,7127,7129,7151,7159,7177,7187,7193,7207,7211,7213,7219]
private def pp971 : List ℕ := [7229,7237,7243,7247,7253,7283,7297,7307,7309,7321,7331,7333,7349,7351,7369]
private def pp986 : List ℕ := [7393,7411,7417,7433,7451,7457,7459,7477,7481,7487,7489,7499,7507,7517,7523]
private def pp1001 : List ℕ := [7529,7537,7541,7547,7549,7559,7561,7573,7577,7583,7589,7591,7603,7607,7621]
private def pp1016 : List ℕ := [7639,7643,7649,7669,7673,7681,7687,7691,7699,7703,7717,7723,7727,7741,7753]
private def pp1031 : List ℕ := [7757,7759,7789,7793,7817,7823,7829,7841,7853,7867,7873,7877,7879,7883,7901]
private def pp1046 : List ℕ := [7907,7919,7921,7927,7933,7937,7949,7951,7963,7993,8009,8011,8017,8039,8053]
private def pp1061 : List ℕ := [8059,8069,8081,8087,8089,8093,8101,8111,8117,8123,8147,8161,8167,8171,8179]
private def pp1076 : List ℕ := [8191,8192,8209,8219,8221,8231,8233,8237,8243,8263,8269,8273,8287,8291,8293]
private def pp1091 : List ℕ := [8297,8311,8317,8329,8353,8363,8369,8377,8387,8389,8419,8423,8429,8431,8443]
private def pp1106 : List ℕ := [8447,8461,8467,8501,8513,8521,8527,8537,8539,8543,8563,8573,8581,8597,8599]
private def pp1121 : List ℕ := [8609,8623,8627,8629,8641,8647,8663,8669,8677,8681,8689,8693,8699]
private def pp1134 : List ℕ := [8707,8713,8719,8731,8737,8741,8747,8753,8761,8779,8783,8803]
private def pp1146 : List ℕ := [8807,8819,8821,8831,8837,8839,8849,8861,8863,8867,8887,8893]
private def pp1158 : List ℕ := [8923,8929,8933,8941,8951,8963,8969,8971,8999,9001,9007,9011]
private def pp1170 : List ℕ := [9013,9029,9041,9043,9049,9059,9067,9091,9103,9109,9127,9133]
private def pp1182 : List ℕ := [9137,9151,9157,9161,9173,9181,9187,9199,9203,9209,9221,9227]
private def pp1194 : List ℕ := [9239,9241,9257,9277,9281,9283,9293,9311,9319,9323,9337,9341]
private def pp1206 : List ℕ := [9343,9349,9371,9377,9391,9397,9403,9409,9413,9419]
private def pp1216 : List ℕ := [9421,9431,9433,9437,9439,9461,9463,9467,9473]
private def pp1225 : List ℕ := [9479,9491,9497,9511,9521,9533,9539,9547]
private def pp1233 : List ℕ := [9551,9587,9601,9613,9619,9623,9629,9631]
private def pp1241 : List ℕ := [9643,9649,9661,9677,9679,9689,9697,9719]
private def pp1249 : List ℕ := [9721,9733,9739,9743,9749,9767,9769]
private def pp1256 : List ℕ := [9781,9787,9791,9803,9811,9817,9829]
private def pp1263 : List ℕ := [9833,9839,9851,9857,9859,9871,9883]
private def pp1270 : List ℕ := [9887,9901,9907,9923,9929,9931]
private def pp1276 : List ℕ := [9941,9949,9967,9973,10007,10009]
private def pp1282 : List ℕ := [10037,10039,10061,10067,10069,10079]
private def pp1288 : List ℕ := [10091,10093,10099,10103,10111]
private def pp1293 : List ℕ := [10133,10139,10141,10151,10159]
private def pp1298 : List ℕ := [10163,10169,10177,10181,10193]
private def pp1303 : List ℕ := [10201,10211,10223,10243,10247]
private def pp1308 : List ℕ := [10253,10259,10267,10271,10273]
private def pp1313 : List ℕ := [10289,10301,10303,10313,10321]
private def pp1318 : List ℕ := [10331,10333,10337,10343,10357]
private def pp1323 : List ℕ := [10369,10391,10399,10427,10429]
private def pp1328 : List ℕ := [10433,10453,10457,10459]
private def pp1332 : List ℕ := [10463,10477,10487,10499]
private def pp1336 : List ℕ := [10501,10513,10529,10531]
private def pp1340 : List ℕ := [10559,10567,10589,10597]
private def pp1344 : List ℕ := [10601,10607,10609,10613]
private def pp1348 : List ℕ := [10627,10631,10639,10651]
private def pp1352 : List ℕ := [10657,10663,10667,10687]
private def pp1356 : List ℕ := [10691,10709,10711,10723]
private def pp1360 : List ℕ := [10729,10733,10739]
private def pp1363 : List ℕ := [10753,10771,10781]
private def pp1366 : List ℕ := [10789,10799,10831]
private def pp1369 : List ℕ := [10837,10847,10853]
private def pp1372 : List ℕ := [10859,10861,10867]
private def pp1375 : List ℕ := [10883,10889,10891]
private def pp1378 : List ℕ := [10903,10909,10937]
private def pp1381 : List ℕ := [10939,10949,10957]
private def pp1384 : List ℕ := [10973,10979,10987]
private def pp1387 : List ℕ := [10993,11003,11027]
private def pp1390 : List ℕ := [11047,11057]
private def pp1392 : List ℕ := [11059,11069]
private def pp1394 : List ℕ := [11071,11083]
private def pp1396 : List ℕ := [11087,11093]
private def pp1398 : List ℕ := [11113,11117]
private def pp1400 : List ℕ := [11119,11131]
private def pp1402 : List ℕ := [11149,11159]
private def pp1404 : List ℕ := [11161,11171]
private def pp1406 : List ℕ := [11173,11177]
private def pp1408 : List ℕ := [11197,11213]
private def pp1410 : List ℕ := [11239,11243]
private def pp1412 : List ℕ := [11251,11257]
private def pp1414 : List ℕ := [11261]
private def pp1415 : List ℕ := [11273]
private def pp1416 : List ℕ := [11279]
private def pp1417 : List ℕ := [11287]
private def pp1418 : List ℕ := [11299]
private def pp1419 : List ℕ := [11311]
private def pp1420 : List ℕ := [11317]
private def pp1421 : List ℕ := [11321]
private def pp1422 : List ℕ := [11329]
private def pp1423 : List ℕ := [11351]
private def pp1424 : List ℕ := [11353]
private def pp1425 : List ℕ := [11369]
private def pp1426 : List ℕ := [11383]
private def pp1427 : List ℕ := [11393]
private def pp1428 : List ℕ := [11399]
private def pp1429 : List ℕ := [11411]
private def pp1430 : List ℕ := [11423]
private def pp1431 : List ℕ := [11437]
private def pp1432 : List ℕ := [11443]
private def pp1433 : List ℕ := [11447]
private def pp1434 : List ℕ := [11449]
private def pp1435 : List ℕ := [11467]
private def pp1436 : List ℕ := [11471]
private def pp1437 : List ℕ := [11483]
private def pp1438 : List ℕ := [11489]
private def pp1439 : List ℕ := [11491]
private def qsJ0 := pp86 ++ pp101
private def qsJ1 := pp116 ++ pp131
private def qsJ2 := pp146 ++ pp161
private def qsJ3 := pp176 ++ pp191
private def qsJ4 := pp206 ++ pp221
private def qsJ5 := pp236 ++ pp251
private def qsJ6 := pp266 ++ pp281
private def qsJ7 := pp296 ++ pp311
private def qsJ8 := pp326 ++ pp341
private def qsJ9 := pp356 ++ pp371
private def qsJ10 := pp386 ++ pp401
private def qsJ11 := pp416 ++ pp431
private def qsJ12 := pp446 ++ pp461
private def qsJ13 := pp476 ++ pp491
private def qsJ14 := pp506 ++ pp521
private def qsJ15 := pp536 ++ pp551
private def qsJ16 := pp566 ++ pp581
private def qsJ17 := pp596 ++ pp611
private def qsJ18 := pp626 ++ pp641
private def qsJ19 := pp656 ++ pp671
private def qsJ20 := pp686 ++ pp701
private def qsJ21 := pp716 ++ pp731
private def qsJ22 := pp746 ++ pp761
private def qsJ23 := pp776 ++ pp791
private def qsJ24 := pp806 ++ pp821
private def qsJ25 := pp836 ++ pp851
private def qsJ26 := pp866 ++ pp881
private def qsJ27 := pp896 ++ pp911
private def qsJ28 := pp926 ++ pp941
private def qsJ29 := pp956 ++ pp971
private def qsJ30 := pp986 ++ pp1001
private def qsJ31 := pp1016 ++ pp1031
private def qsJ32 := pp1046 ++ pp1061
private def qsJ33 := pp1076 ++ pp1091
private def qsJ34 := pp1106 ++ pp1121
private def qsJ35 := pp1134 ++ pp1146
private def qsJ36 := pp1158 ++ pp1170
private def qsJ37 := qsJ0 ++ qsJ1
private def qsJ38 := qsJ2 ++ qsJ3
private def qsJ39 := qsJ4 ++ qsJ5
private def qsJ40 := qsJ6 ++ qsJ7
private def qsJ41 := qsJ8 ++ qsJ9
private def qsJ42 := qsJ10 ++ qsJ11
private def qsJ43 := qsJ12 ++ qsJ13
private def qsJ44 := qsJ14 ++ qsJ15
private def qsJ45 := qsJ16 ++ qsJ17
private def qsJ46 := qsJ18 ++ qsJ19
private def qsJ47 := qsJ20 ++ qsJ21
private def qsJ48 := qsJ22 ++ qsJ23
private def qsJ49 := qsJ24 ++ qsJ25
private def qsJ50 := qsJ26 ++ qsJ27
private def qsJ51 := qsJ28 ++ qsJ29
private def qsJ52 := qsJ30 ++ qsJ31
private def qsJ53 := qsJ32 ++ qsJ33
private def qsJ54 := qsJ34 ++ qsJ35
private def qsJ55 := qsJ37 ++ qsJ38
private def qsJ56 := qsJ39 ++ qsJ40
private def qsJ57 := qsJ41 ++ qsJ42
private def qsJ58 := qsJ43 ++ qsJ44
private def qsJ59 := qsJ45 ++ qsJ46
private def qsJ60 := qsJ47 ++ qsJ48
private def qsJ61 := qsJ49 ++ qsJ50
private def qsJ62 := qsJ51 ++ qsJ52
private def qsJ63 := qsJ53 ++ qsJ54
private def qsJ64 := qsJ55 ++ qsJ56
private def qsJ65 := qsJ57 ++ qsJ58
private def qsJ66 := qsJ59 ++ qsJ60
private def qsJ67 := qsJ61 ++ qsJ62
private def qsJ68 := qsJ63 ++ qsJ36
private def qsJ69 := qsJ64 ++ qsJ65
private def qsJ70 := qsJ66 ++ qsJ67
private def qsJ71 := qsJ69 ++ qsJ70
private def qsJ72 := qsJ71 ++ qsJ68
private def qsJ73 := pp1182 ++ pp1194
private def qsJ74 := pp1206 ++ pp1216
private def qsJ75 := pp1225 ++ pp1233
private def qsJ76 := pp1241 ++ pp1249
private def qsJ77 := pp1256 ++ pp1263
private def qsJ78 := pp1270 ++ pp1276
private def qsJ79 := pp1282 ++ pp1288
private def qsJ80 := pp1293 ++ pp1298
private def qsJ81 := pp1303 ++ pp1308
private def qsJ82 := pp1313 ++ pp1318
private def qsJ83 := pp1323 ++ pp1328
private def qsJ84 := pp1332 ++ pp1336
private def qsJ85 := pp1340 ++ pp1344
private def qsJ86 := pp1348 ++ pp1352
private def qsJ87 := pp1356 ++ pp1360
private def qsJ88 := pp1363 ++ pp1366
private def qsJ89 := pp1369 ++ pp1372
private def qsJ90 := qsJ73 ++ qsJ74
private def qsJ91 := qsJ75 ++ qsJ76
private def qsJ92 := qsJ77 ++ qsJ78
private def qsJ93 := qsJ79 ++ qsJ80
private def qsJ94 := qsJ81 ++ qsJ82
private def qsJ95 := qsJ83 ++ qsJ84
private def qsJ96 := qsJ85 ++ qsJ86
private def qsJ97 := qsJ87 ++ qsJ88
private def qsJ98 := qsJ89 ++ pp1375
private def qsJ99 := qsJ90 ++ qsJ91
private def qsJ100 := qsJ92 ++ qsJ93
private def qsJ101 := qsJ94 ++ qsJ95
private def qsJ102 := qsJ96 ++ qsJ97
private def qsJ103 := qsJ99 ++ qsJ100
private def qsJ104 := qsJ101 ++ qsJ102
private def qsJ105 := qsJ103 ++ qsJ104
private def qsJ106 := qsJ105 ++ qsJ98
private def qsJ107 := pp1378 ++ pp1381
private def qsJ108 := pp1384 ++ pp1387
private def qsJ109 := pp1390 ++ pp1392
private def qsJ110 := pp1394 ++ pp1396
private def qsJ111 := pp1398 ++ pp1400
private def qsJ112 := pp1402 ++ pp1404
private def qsJ113 := pp1406 ++ pp1408
private def qsJ114 := pp1410 ++ pp1412
private def qsJ115 := pp1414 ++ pp1415
private def qsJ116 := pp1416 ++ pp1417
private def qsJ117 := pp1418 ++ pp1419
private def qsJ118 := pp1420 ++ pp1421
private def qsJ119 := pp1422 ++ pp1423
private def qsJ120 := pp1424 ++ pp1425
private def qsJ121 := pp1426 ++ pp1427
private def qsJ122 := pp1428 ++ pp1429
private def qsJ123 := pp1430 ++ pp1431
private def qsJ124 := pp1432 ++ pp1433
private def qsJ125 := pp1434 ++ pp1435
private def qsJ126 := pp1436 ++ pp1437
private def qsJ127 := pp1438 ++ pp1439
private def qsJ128 := qsJ107 ++ qsJ108
private def qsJ129 := qsJ109 ++ qsJ110
private def qsJ130 := qsJ111 ++ qsJ112
private def qsJ131 := qsJ113 ++ qsJ114
private def qsJ132 := qsJ115 ++ qsJ116
private def qsJ133 := qsJ117 ++ qsJ118
private def qsJ134 := qsJ119 ++ qsJ120
private def qsJ135 := qsJ121 ++ qsJ122
private def qsJ136 := qsJ123 ++ qsJ124
private def qsJ137 := qsJ125 ++ qsJ126
private def qsJ138 := qsJ128 ++ qsJ129
private def qsJ139 := qsJ130 ++ qsJ131
private def qsJ140 := qsJ132 ++ qsJ133
private def qsJ141 := qsJ134 ++ qsJ135
private def qsJ142 := qsJ136 ++ qsJ137
private def qsJ143 := qsJ138 ++ qsJ139
private def qsJ144 := qsJ140 ++ qsJ141
private def qsJ145 := qsJ142 ++ qsJ127
private def qsJ146 := qsJ143 ++ qsJ144
private def qsJ147 := qsJ146 ++ qsJ145


private theorem beq_true {a b : ℕ} (h : Nat.beq a b = true) : a = b :=
  Nat.eq_of_beq_eq_true h

private theorem beq_false {a b : ℕ} (h : Nat.beq a b = false) : a ≠ b :=
  Nat.ne_of_beq_eq_false h

private theorem ble_true {a b : ℕ} (h : Nat.ble a b = true) : a ≤ b :=
  Nat.le_of_ble_eq_true h

private theorem ble_false {a b : ℕ} (h : Nat.ble a b = false) : b < a :=
  Nat.lt_of_not_le (Nat.not_le_of_not_ble_eq_true (by rw [h]; decide))

private def noDivFrom (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
    match Nat.ble (Nat.mul d d) p with
    | false => true
    | true =>
      match Nat.beq (Nat.mod p d) 0 with
      | true => false
      | false => noDivFrom p fuel (Nat.add d 1)

private theorem noDivFrom_spec (p fuel d : ℕ) (h : noDivFrom p fuel d = true) :
    ∀ k, d ≤ k → k < d + fuel → k * k ≤ p → ¬ (k ∣ p) := by
  induction fuel generalizing d with
  | zero => intro k hk1 hk2; omega
  | succ fuel ih =>
    simp only [noDivFrom] at h
    cases hle : Nat.ble (Nat.mul d d) p with
    | false =>
      have hgt : p < d * d := ble_false hle
      intro k hk1 _ hsq
      have : d * d ≤ k * k := Nat.mul_le_mul hk1 hk1
      omega
    | true =>
      rw [hle] at h
      cases hmod : Nat.beq (Nat.mod p d) 0 with
      | true => rw [hmod] at h; cases h
      | false =>
        rw [hmod] at h
        have hne : p % d ≠ 0 := beq_false hmod
        intro k hk1 hk2 hsq hdvd
        by_cases hkd : k = d
        · subst hkd
          exact hne (Nat.mod_eq_zero_of_dvd hdvd)
        · exact ih (d + 1) h k (by omega) (by omega) hsq hdvd

private theorem noDivFrom_of_prime (p fuel d : ℕ) (hp : p.Prime) (hd : 2 ≤ d) :
    noDivFrom p fuel d = true := by
  induction fuel generalizing d with
  | zero => rfl
  | succ fuel ih =>
    simp only [noDivFrom]
    cases hle : Nat.ble (Nat.mul d d) p with
    | false => rfl
    | true =>
      have hsq : d * d ≤ p := ble_true hle
      have hne : p % d ≠ 0 := by
        intro h0
        have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero h0
        have hlt : d < p := by nlinarith
        rcases hp.eq_one_or_self_of_dvd d hdvd with h | h <;> omega
      have hbf : Nat.beq (Nat.mod p d) 0 = false := by
        cases hm : Nat.beq (Nat.mod p d) 0 with
        | false => rfl
        | true => exact absurd (beq_true hm) hne
      rw [hbf]
      exact ih (d + 1) (by omega)

private theorem small_prime_500 (p : ℕ) (h2 : 2 ≤ p) (hlt : p < 500)
    (hnd : noDivFrom p 23 2 = true) : p.Prime := by
  by_contra hnp
  have hne1 : p ≠ 1 := by omega
  have hmp : p.minFac.Prime := Nat.minFac_prime hne1
  have hmdvd : p.minFac ∣ p := Nat.minFac_dvd p
  have hmsq : p.minFac * p.minFac ≤ p := by
    have := Nat.minFac_sq_le_self (by omega) hnp
    nlinarith
  have hm2 : 2 ≤ p.minFac := hmp.two_le
  have hmlt : p.minFac < 2 + 23 := by nlinarith
  exact noDivFrom_spec p 23 2 hnd p.minFac hm2 hmlt hmsq hmdvd

private def allBin (f : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, lo, len => if len = 0 then true else f lo
  | d + 1, lo, len =>
    let half := 2 ^ d
    if len ≤ half then allBin f d lo len
    else allBin f d lo half && allBin f d (lo + half) (len - half)

private theorem allBin_true (f : ℕ → Bool) (d lo len : ℕ) (hlen : len ≤ 2 ^ d)
    (h : allBin f d lo len = true) :
    ∀ x, lo ≤ x → x < lo + len → f x = true := by
  induction d generalizing lo len with
  | zero =>
    intro x hx1 hx2
    have hlen1 : len = 1 := by omega
    subst hlen1
    have hx : x = lo := by omega
    subst hx
    simpa [allBin] using h
  | succ d ih =>
    simp only [allBin] at h
    split_ifs at h with hle
    · exact ih lo len hle h
    · simp only [Bool.and_eq_true] at h
      have h2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      intro x hx1 hx2
      by_cases hx : x < lo + 2 ^ d
      · exact ih lo (2 ^ d) le_rfl h.1 x hx1 hx
      · exact ih (lo + 2 ^ d) (len - 2 ^ d) (by omega) h.2 x (by omega) (by omega)

private def primes110 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109]

private theorem primes110_check :
    primes110.all (fun p => 2 ≤ p && p < 500 && noDivFrom p 23 2) = true := by decide +kernel

private theorem primes110_prime : ∀ p ∈ primes110, p.Prime := by
  intro p hp
  have h := List.all_eq_true.mp primes110_check p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact small_prime_500 p h.1.1 h.1.2 h.2

private theorem primes110_complete_check :
    allBin (fun p => !(2 ≤ p && noDivFrom p 23 2) || primes110.contains p) 7 0 113 = true := by
  decide +kernel

private theorem prime_lt_113_mem (p : ℕ) (hp : p.Prime) (hlt : p < 113) : p ∈ primes110 := by
  have h := allBin_true _ 7 0 113 (by omega) primes110_complete_check p (by omega) (by omega)
  have h2 : 2 ≤ p := hp.two_le
  have hnd : noDivFrom p 23 2 = true := noDivFrom_of_prime p 23 2 hp (by omega)
  simp only [h2, decide_true, hnd, Bool.and_self, Bool.not_true, Bool.false_or,
    List.contains_eq_mem, decide_eq_true_eq] at h
  exact h

private def firstDiv (n : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: tl =>
    match Nat.beq (Nat.mod n p) 0 with
    | true => p
    | false => firstDiv n tl

private theorem firstDiv_zero (n : ℕ) (l : List ℕ) (hpos : ∀ p ∈ l, 0 < p)
    (h : firstDiv n l = 0) :
    ∀ p ∈ l, ¬ (p ∣ n) := by
  induction l with
  | nil => intro p hp; simp at hp
  | cons p tl ih =>
    simp only [firstDiv] at h
    cases hmod : Nat.beq (Nat.mod n p) 0 with
    | true =>
      rw [hmod] at h
      have hp0 : 0 < p := hpos p (List.mem_cons_self ..)
      have hpz : p = 0 := h
      omega
    | false =>
      rw [hmod] at h
      intro q hq
      rcases List.mem_cons.mp hq with rfl | htl
      · intro hdvd; exact beq_false hmod (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih (fun r hr => hpos r (List.mem_cons_of_mem _ hr)) h q htl

private theorem firstDiv_ne_zero (n : ℕ) (l : List ℕ) (hpos : ∀ p ∈ l, 0 < p)
    (hne : firstDiv n l ≠ 0) : firstDiv n l ∈ l ∧ firstDiv n l ∣ n := by
  induction l with
  | nil => simp [firstDiv] at hne
  | cons p tl ih =>
    simp only [firstDiv] at hne ⊢
    cases hmod : Nat.beq (Nat.mod n p) 0 with
    | true =>
      exact ⟨List.mem_cons_self .., Nat.dvd_of_mod_eq_zero (beq_true hmod)⟩
    | false =>
      rw [hmod] at hne
      have hrec := ih (fun q hq => hpos q (List.mem_cons_of_mem _ hq)) hne
      exact ⟨List.mem_cons_of_mem _ hrec.1, hrec.2⟩

private def divOut (p : ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel + 1, n =>
    match Nat.beq (Nat.mod n p) 0 with
    | true => divOut p fuel (Nat.div n p)
    | false => n

private theorem divOut_eq_one (p fuel n : ℕ) (h : divOut p fuel n = 1) :
    ∃ k, n = p ^ k := by
  induction fuel generalizing n with
  | zero => exact ⟨0, by simpa [divOut] using h⟩
  | succ fuel ih =>
    simp only [divOut] at h
    cases hmod : Nat.beq (Nat.mod n p) 0 with
    | true =>
      rw [hmod] at h
      rcases ih (n / p) h with ⟨k, hk⟩
      refine ⟨k + 1, ?_⟩
      have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero (beq_true hmod)
      rw [pow_succ', ← hk, Nat.mul_div_cancel' hdvd]
    | false =>
      rw [hmod] at h
      exact ⟨0, by simpa using h⟩

private theorem divOut_pow (p fuel k : ℕ) (hp : 2 ≤ p) (hk : k ≤ fuel) :
    divOut p fuel (p ^ k) = 1 := by
  induction fuel generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ fuel ih =>
    cases k with
    | zero =>
      simp only [pow_zero, divOut]
      have hmod : 1 % p ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
      cases hm : Nat.beq (Nat.mod 1 p) 0 with
      | false => rfl
      | true => exact absurd (beq_true hm) hmod
    | succ k =>
      simp only [divOut]
      have hmod : Nat.mod (p ^ (k + 1)) p = 0 := by
        change p ^ (k + 1) % p = 0
        rw [pow_succ', Nat.mul_mod_right]
      rw [hmod]
      have hdiv : Nat.div (p ^ (k + 1)) p = p ^ k := by
        change p ^ (k + 1) / p = p ^ k
        rw [pow_succ', Nat.mul_div_right _ (by omega)]
      rw [hdiv]
      exact ih k (by omega)

private theorem divOut_dvd_and_not_dvd (p fuel n : ℕ) (hp : 2 ≤ p) (hn : n < 2 ^ fuel) :
    divOut p fuel n ∣ n ∧ (n ≠ 0 → ¬ (p ∣ divOut p fuel n)) ∧
    ∃ k, n = p ^ k * divOut p fuel n := by
  induction fuel generalizing n with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0
    exact ⟨dvd_refl 0, fun h => absurd rfl h, 0, by simp [divOut]⟩
  | succ fuel ih =>
    simp only [divOut]
    cases hmod : Nat.beq (Nat.mod n p) 0 with
    | true =>
      have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero (beq_true hmod)
      have hlt : n / p < 2 ^ fuel := by
        have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        have hle : n / p ≤ n / 2 := Nat.div_le_div_left hp (by omega)
        omega
      rcases ih (n / p) hlt with ⟨h1, h2, k, hk⟩
      refine ⟨dvd_trans h1 (Nat.div_dvd_of_dvd hdvd), fun hn0 => ?_, k + 1, ?_⟩
      · apply h2
        intro hq0
        have := Nat.mul_div_cancel' hdvd
        rw [hq0, mul_zero] at this
        exact hn0 this.symm
      · calc n = p * (n / p) := (Nat.mul_div_cancel' hdvd).symm
          _ = p * (p ^ k * divOut p fuel (n / p)) := congrArg (p * ·) hk
          _ = p ^ (k + 1) * divOut p fuel (n / p) := by rw [pow_succ', mul_assoc]
    | false =>
      refine ⟨dvd_refl n, fun _ hdvd => beq_false hmod (Nat.mod_eq_zero_of_dvd hdvd), 0, by simp⟩

private def isPrimePow110 (n : ℕ) : Bool :=
  match Nat.ble 2 n with
  | false => false
  | true =>
    let p := firstDiv n primes110
    match Nat.beq p 0 with
    | true => true
    | false => Nat.beq (divOut p 14 n) 1

private theorem isPrimePow110_iff (n : ℕ) (hlt : n < 12769) :
    isPrimePow110 n = true ↔ IsPrimePow n := by
  constructor
  · intro h
    simp only [isPrimePow110] at h
    cases h2 : Nat.ble 2 n with
    | false => rw [h2] at h; cases h
    | true =>
      rw [h2] at h
      have h2le : 2 ≤ n := ble_true h2
      dsimp only at h
      cases h0 : Nat.beq (firstDiv n primes110) 0 with
      | true =>
        have hf0 : firstDiv n primes110 = 0 := beq_true h0
        have hpos : ∀ q ∈ primes110, 0 < q := fun q hq => (primes110_prime q hq).pos
        have hno : ∀ p ∈ primes110, ¬ (p ∣ n) := firstDiv_zero n primes110 hpos hf0
        have hprime : n.Prime := by
          by_contra hnp
          have hmp : n.minFac.Prime := Nat.minFac_prime (by omega)
          have hmsq : n.minFac * n.minFac ≤ n := by
            have := Nat.minFac_sq_le_self (by omega) hnp
            nlinarith
          have hmlt : n.minFac < 113 := by nlinarith
          exact hno n.minFac (prime_lt_113_mem _ hmp hmlt) (Nat.minFac_dvd n)
        exact hprime.isPrimePow
      | false =>
        rw [h0] at h
        have hfne : firstDiv n primes110 ≠ 0 := beq_false h0
        have hdiv1 : divOut (firstDiv n primes110) 14 n = 1 := beq_true h
        have hpos : ∀ q ∈ primes110, 0 < q := fun q hq => (primes110_prime q hq).pos
        have hfd := firstDiv_ne_zero n primes110 hpos hfne
        have hp : (firstDiv n primes110).Prime := primes110_prime _ hfd.1
        rcases divOut_eq_one _ 14 n hdiv1 with ⟨k, hk⟩
        have hkpos : 0 < k := by
          by_contra hk0
          have : k = 0 := by omega
          subst this; simp at hk; omega
        rw [isPrimePow_nat_iff]
        exact ⟨firstDiv n primes110, k, hp, hkpos, hk.symm⟩
  · intro hpp
    rw [isPrimePow_nat_iff] at hpp
    rcases hpp with ⟨r, k, hr, hkpos, rfl⟩
    have h2le : 2 ≤ r ^ k := by
      calc 2 ≤ r := hr.two_le
        _ = r ^ 1 := (pow_one r).symm
        _ ≤ r ^ k := Nat.pow_le_pow_right hr.pos hkpos
    simp only [isPrimePow110]
    have hb2 : Nat.ble 2 (r ^ k) = true := Nat.ble_eq.mpr h2le
    rw [hb2]
    dsimp only
    cases h0 : Nat.beq (firstDiv (r ^ k) primes110) 0 with
    | true => rfl
    | false =>
      have hfne : firstDiv (r ^ k) primes110 ≠ 0 := beq_false h0
      have hpos : ∀ q ∈ primes110, 0 < q := fun q hq => (primes110_prime q hq).pos
      have hfd := firstDiv_ne_zero (r ^ k) primes110 hpos hfne
      have hp : (firstDiv (r ^ k) primes110).Prime := primes110_prime _ hfd.1
      have hdvd_r : firstDiv (r ^ k) primes110 ∣ r := hp.dvd_of_dvd_pow hfd.2
      have heq_r : firstDiv (r ^ k) primes110 = r := by
        rcases hr.eq_one_or_self_of_dvd _ hdvd_r with h1 | h2
        · exact absurd h1 hp.ne_one
        · exact h2
      rw [heq_r]
      have hk14 : k ≤ 14 := by
        by_contra hgt
        have h15 : 15 ≤ k := by omega
        have hpow : 2 ^ 15 ≤ r ^ k :=
          le_trans (Nat.pow_le_pow_right (by omega) h15) (Nat.pow_le_pow_left hr.two_le k)
        omega
      rw [divOut_pow r 14 k hr.two_le hk14]
      rfl

private def noPPBetween (lo : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 =>
    match isPrimePow110 lo with
    | true => false
    | false => noPPBetween (Nat.add lo 1) len

private theorem noPPBetween_spec (lo len : ℕ) (hhi : lo + len ≤ 12769)
    (h : noPPBetween lo len = true) :
    ∀ m, lo ≤ m → m < lo + len → ¬ IsPrimePow m := by
  induction len generalizing lo with
  | zero => intro m h1 h2; omega
  | succ len ih =>
    simp only [noPPBetween] at h
    cases hpp_b : isPrimePow110 lo with
    | true => rw [hpp_b] at h; cases h
    | false =>
      rw [hpp_b] at h
      intro m h1 h2
      by_cases hm : m = lo
      · subst hm
        intro hpp
        have := (isPrimePow110_iff m (by omega)).mpr hpp
        rw [hpp_b] at this; cases this
      · exact ih (lo + 1) (by omega) h m (by omega) (by omega)

private theorem count_eq_of_no_pp (a b : ℕ) (hab : a ≤ b)
    (hno : ∀ m, a ≤ m → m < b → ¬ IsPrimePow m) :
    Nat.count IsPrimePow b = Nat.count IsPrimePow a := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; rfl
  | succ b ih =>
    by_cases heq : a = b + 1
    · subst heq; rfl
    · have hab' : a ≤ b := by omega
      rw [Nat.count_succ, if_neg (hno b hab' (by omega)), add_zero]
      exact ih hab' (fun m hm1 hm2 => hno m hm1 (by omega))

private def checkQList : ℕ → List ℕ → Bool
  | _, [] => true
  | prev, q :: tl =>
    match Nat.ble (Nat.add prev 1) q with
    | false => false
    | true =>
      match Nat.ble q 12768 with
      | false => false
      | true =>
        match isPrimePow110 q with
        | false => false
        | true =>
          match noPPBetween (Nat.add prev 1) (Nat.sub (Nat.sub q prev) 1) with
          | false => false
          | true => checkQList q tl

private theorem checkQList_map_aux (prev idx : ℕ) (qs : List ℕ)
    (hcnt : Nat.count IsPrimePow (prev + 1) = idx)
    (h : checkQList prev qs = true) :
    (List.range' idx qs.length).map OMA.S_oeis_a380414.q = qs ∧
    Nat.count IsPrimePow (qs.getLastD prev + 1) = idx + qs.length := by
  induction qs generalizing prev idx with
  | nil => simp [List.getLastD, hcnt]
  | cons qk tl ih =>
    simp only [checkQList] at h
    cases h1 : Nat.ble (Nat.add prev 1) qk with
    | false => rw [h1] at h; cases h
    | true =>
      rw [h1] at h
      cases h2 : Nat.ble qk 12768 with
      | false => rw [h2] at h; cases h
      | true =>
        rw [h2] at h
        cases h3 : isPrimePow110 qk with
        | false => rw [h3] at h; cases h
        | true =>
          rw [h3] at h
          cases h4 : noPPBetween (Nat.add prev 1) (Nat.sub (Nat.sub qk prev) 1) with
          | false => rw [h4] at h; cases h
          | true =>
            rw [h4] at h
            have hlt : prev + 1 ≤ qk := ble_true h1
            have hlt12 : qk ≤ 12768 := ble_true h2
            have hpp : IsPrimePow qk := (isPrimePow110_iff qk (by omega)).mp h3
            have hno : ∀ m, prev + 1 ≤ m → m < qk → ¬ IsPrimePow m := by
              have := noPPBetween_spec (prev + 1) (qk - prev - 1) (by omega) h4
              intro m hm1 hm2; exact this m hm1 (by omega)
            have hcnt_q : Nat.count IsPrimePow qk = idx := by
              rw [count_eq_of_no_pp (prev + 1) qk (by omega) hno, hcnt]
            have hq_eq : OMA.S_oeis_a380414.q idx = qk := by
              rw [OMA.S_oeis_a380414.q, ← hcnt_q]
              exact Nat.nth_count hpp
            have hcnt_q1 : Nat.count IsPrimePow (qk + 1) = idx + 1 := by
              rw [Nat.count_succ, if_pos hpp, hcnt_q]
            rcases ih qk (idx + 1) hcnt_q1 h with ⟨hmap, hlast⟩
            constructor
            · simp only [List.length_cons, List.range'_succ, List.map_cons, hq_eq, hmap]
            · cases tl with
              | nil => simpa [List.getLastD] using hcnt_q1
              | cons t2 tl2 =>
                have hgl : (qk :: t2 :: tl2).getLastD prev = (t2 :: tl2).getLastD qk := rfl
                rw [hgl, hlast]
                simp only [List.length_cons]
                omega

private theorem checkQList_map (prev idx len last : ℕ) (qs : List ℕ)
    (hlen : qs.length = len) (hlast : qs.getLastD prev = last)
    (hcnt : Nat.count IsPrimePow (prev + 1) = idx)
    (h : checkQList prev qs = true) :
    (List.range' idx len).map OMA.S_oeis_a380414.q = qs ∧
    Nat.count IsPrimePow (last + 1) = idx + len := by
  have hs := checkQList_map_aux prev idx qs hcnt h
  rw [hlen, hlast] at hs
  exact hs

private theorem hcnt_0 : Nat.count IsPrimePow (0 + 1) = 0 := by
  rw [Nat.count_succ, Nat.count_zero, if_neg not_isPrimePow_zero]

private theorem combine {a m n : ℕ} {x y : List ℕ}
    (h : (List.range' a m).map q = x) (k : (List.range' (a+m) n).map q = y) :
    (List.range' a (m+n)).map q = x ++ y := by
  have e := List.range'_append (s := a) (m := m) (n := n) (step := 1)
  simp only [one_mul] at e
  rw [← e,List.map_append,h,k]

private theorem qStep0 : (List.range' 0 15).map q = pp0 ∧ Nat.count IsPrimePow (27 + 1) = 15 :=
  checkQList_map 0 0 15 27 pp0 rfl rfl hcnt_0 (by decide +kernel)
private theorem qStep15 : (List.range' 15 15).map q = pp15 ∧ Nat.count IsPrimePow (73 + 1) = 30 :=
  checkQList_map 27 15 15 73 pp15 rfl rfl qStep0.2 (by decide +kernel)
private theorem qStep30 : (List.range' 30 15).map q = pp30 ∧ Nat.count IsPrimePow (131 + 1) = 45 :=
  checkQList_map 73 30 15 131 pp30 rfl rfl qStep15.2 (by decide +kernel)
private theorem qStep45 : (List.range' 45 15).map q = pp45 ∧ Nat.count IsPrimePow (199 + 1) = 60 :=
  checkQList_map 131 45 15 199 pp45 rfl rfl qStep30.2 (by decide +kernel)
private theorem qStep60 : (List.range' 60 15).map q = pp60 ∧ Nat.count IsPrimePow (277 + 1) = 75 :=
  checkQList_map 199 60 15 277 pp60 rfl rfl qStep45.2 (by decide +kernel)
private theorem qStep75 : (List.range' 75 11).map q = pp75 ∧ Nat.count IsPrimePow (343 + 1) = 86 :=
  checkQList_map 277 75 11 343 pp75 rfl rfl qStep60.2 (by decide +kernel)
private theorem qStep86 : (List.range' 86 15).map q = pp86 ∧ Nat.count IsPrimePow (421 + 1) = 101 :=
  checkQList_map 343 86 15 421 pp86 rfl rfl qStep75.2 (by decide +kernel)
private theorem qStep101 : (List.range' 101 15).map q = pp101 ∧ Nat.count IsPrimePow (509 + 1) = 116 :=
  checkQList_map 421 101 15 509 pp101 rfl rfl qStep86.2 (by decide +kernel)
private theorem qStep116 : (List.range' 116 15).map q = pp116 ∧ Nat.count IsPrimePow (601 + 1) = 131 :=
  checkQList_map 509 116 15 601 pp116 rfl rfl qStep101.2 (by decide +kernel)
private theorem qStep131 : (List.range' 131 15).map q = pp131 ∧ Nat.count IsPrimePow (683 + 1) = 146 :=
  checkQList_map 601 131 15 683 pp131 rfl rfl qStep116.2 (by decide +kernel)
private theorem qStep146 : (List.range' 146 15).map q = pp146 ∧ Nat.count IsPrimePow (787 + 1) = 161 :=
  checkQList_map 683 146 15 787 pp146 rfl rfl qStep131.2 (by decide +kernel)
private theorem qStep161 : (List.range' 161 15).map q = pp161 ∧ Nat.count IsPrimePow (881 + 1) = 176 :=
  checkQList_map 787 161 15 881 pp161 rfl rfl qStep146.2 (by decide +kernel)
private theorem qStep176 : (List.range' 176 15).map q = pp176 ∧ Nat.count IsPrimePow (983 + 1) = 191 :=
  checkQList_map 881 176 15 983 pp176 rfl rfl qStep161.2 (by decide +kernel)
private theorem qStep191 : (List.range' 191 15).map q = pp191 ∧ Nat.count IsPrimePow (1069 + 1) = 206 :=
  checkQList_map 983 191 15 1069 pp191 rfl rfl qStep176.2 (by decide +kernel)
private theorem qStep206 : (List.range' 206 15).map q = pp206 ∧ Nat.count IsPrimePow (1187 + 1) = 221 :=
  checkQList_map 1069 206 15 1187 pp206 rfl rfl qStep191.2 (by decide +kernel)
private theorem qStep221 : (List.range' 221 15).map q = pp221 ∧ Nat.count IsPrimePow (1291 + 1) = 236 :=
  checkQList_map 1187 221 15 1291 pp221 rfl rfl qStep206.2 (by decide +kernel)
private theorem qStep236 : (List.range' 236 15).map q = pp236 ∧ Nat.count IsPrimePow (1409 + 1) = 251 :=
  checkQList_map 1291 236 15 1409 pp236 rfl rfl qStep221.2 (by decide +kernel)
private theorem qStep251 : (List.range' 251 15).map q = pp251 ∧ Nat.count IsPrimePow (1493 + 1) = 266 :=
  checkQList_map 1409 251 15 1493 pp251 rfl rfl qStep236.2 (by decide +kernel)
private theorem qStep266 : (List.range' 266 15).map q = pp266 ∧ Nat.count IsPrimePow (1607 + 1) = 281 :=
  checkQList_map 1493 266 15 1607 pp266 rfl rfl qStep251.2 (by decide +kernel)
private theorem qStep281 : (List.range' 281 15).map q = pp281 ∧ Nat.count IsPrimePow (1709 + 1) = 296 :=
  checkQList_map 1607 281 15 1709 pp281 rfl rfl qStep266.2 (by decide +kernel)
private theorem qStep296 : (List.range' 296 15).map q = pp296 ∧ Nat.count IsPrimePow (1831 + 1) = 311 :=
  checkQList_map 1709 296 15 1831 pp296 rfl rfl qStep281.2 (by decide +kernel)
private theorem qStep311 : (List.range' 311 15).map q = pp311 ∧ Nat.count IsPrimePow (1949 + 1) = 326 :=
  checkQList_map 1831 311 15 1949 pp311 rfl rfl qStep296.2 (by decide +kernel)
private theorem qStep326 : (List.range' 326 15).map q = pp326 ∧ Nat.count IsPrimePow (2053 + 1) = 341 :=
  checkQList_map 1949 326 15 2053 pp326 rfl rfl qStep311.2 (by decide +kernel)
private theorem qStep341 : (List.range' 341 15).map q = pp341 ∧ Nat.count IsPrimePow (2153 + 1) = 356 :=
  checkQList_map 2053 341 15 2153 pp341 rfl rfl qStep326.2 (by decide +kernel)
private theorem qStep356 : (List.range' 356 15).map q = pp356 ∧ Nat.count IsPrimePow (2269 + 1) = 371 :=
  checkQList_map 2153 356 15 2269 pp356 rfl rfl qStep341.2 (by decide +kernel)
private theorem qStep371 : (List.range' 371 15).map q = pp371 ∧ Nat.count IsPrimePow (2377 + 1) = 386 :=
  checkQList_map 2269 371 15 2377 pp371 rfl rfl qStep356.2 (by decide +kernel)
private theorem qStep386 : (List.range' 386 15).map q = pp386 ∧ Nat.count IsPrimePow (2473 + 1) = 401 :=
  checkQList_map 2377 386 15 2473 pp386 rfl rfl qStep371.2 (by decide +kernel)
private theorem qStep401 : (List.range' 401 15).map q = pp401 ∧ Nat.count IsPrimePow (2621 + 1) = 416 :=
  checkQList_map 2473 401 15 2621 pp401 rfl rfl qStep386.2 (by decide +kernel)
private theorem qStep416 : (List.range' 416 15).map q = pp416 ∧ Nat.count IsPrimePow (2713 + 1) = 431 :=
  checkQList_map 2621 416 15 2713 pp416 rfl rfl qStep401.2 (by decide +kernel)
private theorem qStep431 : (List.range' 431 15).map q = pp431 ∧ Nat.count IsPrimePow (2819 + 1) = 446 :=
  checkQList_map 2713 431 15 2819 pp431 rfl rfl qStep416.2 (by decide +kernel)
private theorem qStep446 : (List.range' 446 15).map q = pp446 ∧ Nat.count IsPrimePow (2953 + 1) = 461 :=
  checkQList_map 2819 446 15 2953 pp446 rfl rfl qStep431.2 (by decide +kernel)
private theorem qStep461 : (List.range' 461 15).map q = pp461 ∧ Nat.count IsPrimePow (3079 + 1) = 476 :=
  checkQList_map 2953 461 15 3079 pp461 rfl rfl qStep446.2 (by decide +kernel)
private theorem qStep476 : (List.range' 476 15).map q = pp476 ∧ Nat.count IsPrimePow (3209 + 1) = 491 :=
  checkQList_map 3079 476 15 3209 pp476 rfl rfl qStep461.2 (by decide +kernel)
private theorem qStep491 : (List.range' 491 15).map q = pp491 ∧ Nat.count IsPrimePow (3329 + 1) = 506 :=
  checkQList_map 3209 491 15 3329 pp491 rfl rfl qStep476.2 (by decide +kernel)
private theorem qStep506 : (List.range' 506 15).map q = pp506 ∧ Nat.count IsPrimePow (3461 + 1) = 521 :=
  checkQList_map 3329 506 15 3461 pp506 rfl rfl qStep491.2 (by decide +kernel)
private theorem qStep521 : (List.range' 521 15).map q = pp521 ∧ Nat.count IsPrimePow (3557 + 1) = 536 :=
  checkQList_map 3461 521 15 3557 pp521 rfl rfl qStep506.2 (by decide +kernel)
private theorem qStep536 : (List.range' 536 15).map q = pp536 ∧ Nat.count IsPrimePow (3673 + 1) = 551 :=
  checkQList_map 3557 536 15 3673 pp536 rfl rfl qStep521.2 (by decide +kernel)
private theorem qStep551 : (List.range' 551 15).map q = pp551 ∧ Nat.count IsPrimePow (3793 + 1) = 566 :=
  checkQList_map 3673 551 15 3793 pp551 rfl rfl qStep536.2 (by decide +kernel)
private theorem qStep566 : (List.range' 566 15).map q = pp566 ∧ Nat.count IsPrimePow (3917 + 1) = 581 :=
  checkQList_map 3793 566 15 3917 pp566 rfl rfl qStep551.2 (by decide +kernel)
private theorem qStep581 : (List.range' 581 15).map q = pp581 ∧ Nat.count IsPrimePow (4027 + 1) = 596 :=
  checkQList_map 3917 581 15 4027 pp581 rfl rfl qStep566.2 (by decide +kernel)
private theorem qStep596 : (List.range' 596 15).map q = pp596 ∧ Nat.count IsPrimePow (4153 + 1) = 611 :=
  checkQList_map 4027 596 15 4153 pp596 rfl rfl qStep581.2 (by decide +kernel)
private theorem qStep611 : (List.range' 611 15).map q = pp611 ∧ Nat.count IsPrimePow (4271 + 1) = 626 :=
  checkQList_map 4153 611 15 4271 pp611 rfl rfl qStep596.2 (by decide +kernel)
private theorem qStep626 : (List.range' 626 15).map q = pp626 ∧ Nat.count IsPrimePow (4421 + 1) = 641 :=
  checkQList_map 4271 626 15 4421 pp626 rfl rfl qStep611.2 (by decide +kernel)
private theorem qStep641 : (List.range' 641 15).map q = pp641 ∧ Nat.count IsPrimePow (4523 + 1) = 656 :=
  checkQList_map 4421 641 15 4523 pp641 rfl rfl qStep626.2 (by decide +kernel)
private theorem qStep656 : (List.range' 656 15).map q = pp656 ∧ Nat.count IsPrimePow (4657 + 1) = 671 :=
  checkQList_map 4523 656 15 4657 pp656 rfl rfl qStep641.2 (by decide +kernel)
private theorem qStep671 : (List.range' 671 15).map q = pp671 ∧ Nat.count IsPrimePow (4793 + 1) = 686 :=
  checkQList_map 4657 671 15 4793 pp671 rfl rfl qStep656.2 (by decide +kernel)
private theorem qStep686 : (List.range' 686 15).map q = pp686 ∧ Nat.count IsPrimePow (4933 + 1) = 701 :=
  checkQList_map 4793 686 15 4933 pp686 rfl rfl qStep671.2 (by decide +kernel)
private theorem qStep701 : (List.range' 701 15).map q = pp701 ∧ Nat.count IsPrimePow (5023 + 1) = 716 :=
  checkQList_map 4933 701 15 5023 pp701 rfl rfl qStep686.2 (by decide +kernel)
private theorem qStep716 : (List.range' 716 15).map q = pp716 ∧ Nat.count IsPrimePow (5167 + 1) = 731 :=
  checkQList_map 5023 716 15 5167 pp716 rfl rfl qStep701.2 (by decide +kernel)
private theorem qStep731 : (List.range' 731 15).map q = pp731 ∧ Nat.count IsPrimePow (5303 + 1) = 746 :=
  checkQList_map 5167 731 15 5303 pp731 rfl rfl qStep716.2 (by decide +kernel)
private theorem qStep746 : (List.range' 746 15).map q = pp746 ∧ Nat.count IsPrimePow (5431 + 1) = 761 :=
  checkQList_map 5303 746 15 5431 pp746 rfl rfl qStep731.2 (by decide +kernel)
private theorem qStep761 : (List.range' 761 15).map q = pp761 ∧ Nat.count IsPrimePow (5531 + 1) = 776 :=
  checkQList_map 5431 761 15 5531 pp761 rfl rfl qStep746.2 (by decide +kernel)
private theorem qStep776 : (List.range' 776 15).map q = pp776 ∧ Nat.count IsPrimePow (5669 + 1) = 791 :=
  checkQList_map 5531 776 15 5669 pp776 rfl rfl qStep761.2 (by decide +kernel)
private theorem qStep791 : (List.range' 791 15).map q = pp791 ∧ Nat.count IsPrimePow (5807 + 1) = 806 :=
  checkQList_map 5669 791 15 5807 pp791 rfl rfl qStep776.2 (by decide +kernel)
private theorem qStep806 : (List.range' 806 15).map q = pp806 ∧ Nat.count IsPrimePow (5903 + 1) = 821 :=
  checkQList_map 5807 806 15 5903 pp806 rfl rfl qStep791.2 (by decide +kernel)
private theorem qStep821 : (List.range' 821 15).map q = pp821 ∧ Nat.count IsPrimePow (6073 + 1) = 836 :=
  checkQList_map 5903 821 15 6073 pp821 rfl rfl qStep806.2 (by decide +kernel)
private theorem qStep836 : (List.range' 836 15).map q = pp836 ∧ Nat.count IsPrimePow (6203 + 1) = 851 :=
  checkQList_map 6073 836 15 6203 pp836 rfl rfl qStep821.2 (by decide +kernel)
private theorem qStep851 : (List.range' 851 15).map q = pp851 ∧ Nat.count IsPrimePow (6311 + 1) = 866 :=
  checkQList_map 6203 851 15 6311 pp851 rfl rfl qStep836.2 (by decide +kernel)
private theorem qStep866 : (List.range' 866 15).map q = pp866 ∧ Nat.count IsPrimePow (6427 + 1) = 881 :=
  checkQList_map 6311 866 15 6427 pp866 rfl rfl qStep851.2 (by decide +kernel)
private theorem qStep881 : (List.range' 881 15).map q = pp881 ∧ Nat.count IsPrimePow (6571 + 1) = 896 :=
  checkQList_map 6427 881 15 6571 pp881 rfl rfl qStep866.2 (by decide +kernel)
private theorem qStep896 : (List.range' 896 15).map q = pp896 ∧ Nat.count IsPrimePow (6703 + 1) = 911 :=
  checkQList_map 6571 896 15 6703 pp896 rfl rfl qStep881.2 (by decide +kernel)
private theorem qStep911 : (List.range' 911 15).map q = pp911 ∧ Nat.count IsPrimePow (6833 + 1) = 926 :=
  checkQList_map 6703 911 15 6833 pp911 rfl rfl qStep896.2 (by decide +kernel)
private theorem qStep926 : (List.range' 926 15).map q = pp926 ∧ Nat.count IsPrimePow (6959 + 1) = 941 :=
  checkQList_map 6833 926 15 6959 pp926 rfl rfl qStep911.2 (by decide +kernel)
private theorem qStep941 : (List.range' 941 15).map q = pp941 ∧ Nat.count IsPrimePow (7069 + 1) = 956 :=
  checkQList_map 6959 941 15 7069 pp941 rfl rfl qStep926.2 (by decide +kernel)
private theorem qStep956 : (List.range' 956 15).map q = pp956 ∧ Nat.count IsPrimePow (7219 + 1) = 971 :=
  checkQList_map 7069 956 15 7219 pp956 rfl rfl qStep941.2 (by decide +kernel)
private theorem qStep971 : (List.range' 971 15).map q = pp971 ∧ Nat.count IsPrimePow (7369 + 1) = 986 :=
  checkQList_map 7219 971 15 7369 pp971 rfl rfl qStep956.2 (by decide +kernel)
private theorem qStep986 : (List.range' 986 15).map q = pp986 ∧ Nat.count IsPrimePow (7523 + 1) = 1001 :=
  checkQList_map 7369 986 15 7523 pp986 rfl rfl qStep971.2 (by decide +kernel)
private theorem qStep1001 : (List.range' 1001 15).map q = pp1001 ∧ Nat.count IsPrimePow (7621 + 1) = 1016 :=
  checkQList_map 7523 1001 15 7621 pp1001 rfl rfl qStep986.2 (by decide +kernel)
private theorem qStep1016 : (List.range' 1016 15).map q = pp1016 ∧ Nat.count IsPrimePow (7753 + 1) = 1031 :=
  checkQList_map 7621 1016 15 7753 pp1016 rfl rfl qStep1001.2 (by decide +kernel)
private theorem qStep1031 : (List.range' 1031 15).map q = pp1031 ∧ Nat.count IsPrimePow (7901 + 1) = 1046 :=
  checkQList_map 7753 1031 15 7901 pp1031 rfl rfl qStep1016.2 (by decide +kernel)
private theorem qStep1046 : (List.range' 1046 15).map q = pp1046 ∧ Nat.count IsPrimePow (8053 + 1) = 1061 :=
  checkQList_map 7901 1046 15 8053 pp1046 rfl rfl qStep1031.2 (by decide +kernel)
private theorem qStep1061 : (List.range' 1061 15).map q = pp1061 ∧ Nat.count IsPrimePow (8179 + 1) = 1076 :=
  checkQList_map 8053 1061 15 8179 pp1061 rfl rfl qStep1046.2 (by decide +kernel)
private theorem qStep1076 : (List.range' 1076 15).map q = pp1076 ∧ Nat.count IsPrimePow (8293 + 1) = 1091 :=
  checkQList_map 8179 1076 15 8293 pp1076 rfl rfl qStep1061.2 (by decide +kernel)
private theorem qStep1091 : (List.range' 1091 15).map q = pp1091 ∧ Nat.count IsPrimePow (8443 + 1) = 1106 :=
  checkQList_map 8293 1091 15 8443 pp1091 rfl rfl qStep1076.2 (by decide +kernel)
private theorem qStep1106 : (List.range' 1106 15).map q = pp1106 ∧ Nat.count IsPrimePow (8599 + 1) = 1121 :=
  checkQList_map 8443 1106 15 8599 pp1106 rfl rfl qStep1091.2 (by decide +kernel)
private theorem qStep1121 : (List.range' 1121 13).map q = pp1121 ∧ Nat.count IsPrimePow (8699 + 1) = 1134 :=
  checkQList_map 8599 1121 13 8699 pp1121 rfl rfl qStep1106.2 (by decide +kernel)
private theorem qStep1134 : (List.range' 1134 12).map q = pp1134 ∧ Nat.count IsPrimePow (8803 + 1) = 1146 :=
  checkQList_map 8699 1134 12 8803 pp1134 rfl rfl qStep1121.2 (by decide +kernel)
private theorem qStep1146 : (List.range' 1146 12).map q = pp1146 ∧ Nat.count IsPrimePow (8893 + 1) = 1158 :=
  checkQList_map 8803 1146 12 8893 pp1146 rfl rfl qStep1134.2 (by decide +kernel)
private theorem qStep1158 : (List.range' 1158 12).map q = pp1158 ∧ Nat.count IsPrimePow (9011 + 1) = 1170 :=
  checkQList_map 8893 1158 12 9011 pp1158 rfl rfl qStep1146.2 (by decide +kernel)
private theorem qStep1170 : (List.range' 1170 12).map q = pp1170 ∧ Nat.count IsPrimePow (9133 + 1) = 1182 :=
  checkQList_map 9011 1170 12 9133 pp1170 rfl rfl qStep1158.2 (by decide +kernel)
private theorem qStep1182 : (List.range' 1182 12).map q = pp1182 ∧ Nat.count IsPrimePow (9227 + 1) = 1194 :=
  checkQList_map 9133 1182 12 9227 pp1182 rfl rfl qStep1170.2 (by decide +kernel)
private theorem qStep1194 : (List.range' 1194 12).map q = pp1194 ∧ Nat.count IsPrimePow (9341 + 1) = 1206 :=
  checkQList_map 9227 1194 12 9341 pp1194 rfl rfl qStep1182.2 (by decide +kernel)
private theorem qStep1206 : (List.range' 1206 10).map q = pp1206 ∧ Nat.count IsPrimePow (9419 + 1) = 1216 :=
  checkQList_map 9341 1206 10 9419 pp1206 rfl rfl qStep1194.2 (by decide +kernel)
private theorem qStep1216 : (List.range' 1216 9).map q = pp1216 ∧ Nat.count IsPrimePow (9473 + 1) = 1225 :=
  checkQList_map 9419 1216 9 9473 pp1216 rfl rfl qStep1206.2 (by decide +kernel)
private theorem qStep1225 : (List.range' 1225 8).map q = pp1225 ∧ Nat.count IsPrimePow (9547 + 1) = 1233 :=
  checkQList_map 9473 1225 8 9547 pp1225 rfl rfl qStep1216.2 (by decide +kernel)
private theorem qStep1233 : (List.range' 1233 8).map q = pp1233 ∧ Nat.count IsPrimePow (9631 + 1) = 1241 :=
  checkQList_map 9547 1233 8 9631 pp1233 rfl rfl qStep1225.2 (by decide +kernel)
private theorem qStep1241 : (List.range' 1241 8).map q = pp1241 ∧ Nat.count IsPrimePow (9719 + 1) = 1249 :=
  checkQList_map 9631 1241 8 9719 pp1241 rfl rfl qStep1233.2 (by decide +kernel)
private theorem qStep1249 : (List.range' 1249 7).map q = pp1249 ∧ Nat.count IsPrimePow (9769 + 1) = 1256 :=
  checkQList_map 9719 1249 7 9769 pp1249 rfl rfl qStep1241.2 (by decide +kernel)
private theorem qStep1256 : (List.range' 1256 7).map q = pp1256 ∧ Nat.count IsPrimePow (9829 + 1) = 1263 :=
  checkQList_map 9769 1256 7 9829 pp1256 rfl rfl qStep1249.2 (by decide +kernel)
private theorem qStep1263 : (List.range' 1263 7).map q = pp1263 ∧ Nat.count IsPrimePow (9883 + 1) = 1270 :=
  checkQList_map 9829 1263 7 9883 pp1263 rfl rfl qStep1256.2 (by decide +kernel)
private theorem qStep1270 : (List.range' 1270 6).map q = pp1270 ∧ Nat.count IsPrimePow (9931 + 1) = 1276 :=
  checkQList_map 9883 1270 6 9931 pp1270 rfl rfl qStep1263.2 (by decide +kernel)
private theorem qStep1276 : (List.range' 1276 6).map q = pp1276 ∧ Nat.count IsPrimePow (10009 + 1) = 1282 :=
  checkQList_map 9931 1276 6 10009 pp1276 rfl rfl qStep1270.2 (by decide +kernel)
private theorem qStep1282 : (List.range' 1282 6).map q = pp1282 ∧ Nat.count IsPrimePow (10079 + 1) = 1288 :=
  checkQList_map 10009 1282 6 10079 pp1282 rfl rfl qStep1276.2 (by decide +kernel)
private theorem qStep1288 : (List.range' 1288 5).map q = pp1288 ∧ Nat.count IsPrimePow (10111 + 1) = 1293 :=
  checkQList_map 10079 1288 5 10111 pp1288 rfl rfl qStep1282.2 (by decide +kernel)
private theorem qStep1293 : (List.range' 1293 5).map q = pp1293 ∧ Nat.count IsPrimePow (10159 + 1) = 1298 :=
  checkQList_map 10111 1293 5 10159 pp1293 rfl rfl qStep1288.2 (by decide +kernel)
private theorem qStep1298 : (List.range' 1298 5).map q = pp1298 ∧ Nat.count IsPrimePow (10193 + 1) = 1303 :=
  checkQList_map 10159 1298 5 10193 pp1298 rfl rfl qStep1293.2 (by decide +kernel)
private theorem qStep1303 : (List.range' 1303 5).map q = pp1303 ∧ Nat.count IsPrimePow (10247 + 1) = 1308 :=
  checkQList_map 10193 1303 5 10247 pp1303 rfl rfl qStep1298.2 (by decide +kernel)
private theorem qStep1308 : (List.range' 1308 5).map q = pp1308 ∧ Nat.count IsPrimePow (10273 + 1) = 1313 :=
  checkQList_map 10247 1308 5 10273 pp1308 rfl rfl qStep1303.2 (by decide +kernel)
private theorem qStep1313 : (List.range' 1313 5).map q = pp1313 ∧ Nat.count IsPrimePow (10321 + 1) = 1318 :=
  checkQList_map 10273 1313 5 10321 pp1313 rfl rfl qStep1308.2 (by decide +kernel)
private theorem qStep1318 : (List.range' 1318 5).map q = pp1318 ∧ Nat.count IsPrimePow (10357 + 1) = 1323 :=
  checkQList_map 10321 1318 5 10357 pp1318 rfl rfl qStep1313.2 (by decide +kernel)
private theorem qStep1323 : (List.range' 1323 5).map q = pp1323 ∧ Nat.count IsPrimePow (10429 + 1) = 1328 :=
  checkQList_map 10357 1323 5 10429 pp1323 rfl rfl qStep1318.2 (by decide +kernel)
private theorem qStep1328 : (List.range' 1328 4).map q = pp1328 ∧ Nat.count IsPrimePow (10459 + 1) = 1332 :=
  checkQList_map 10429 1328 4 10459 pp1328 rfl rfl qStep1323.2 (by decide +kernel)
private theorem qStep1332 : (List.range' 1332 4).map q = pp1332 ∧ Nat.count IsPrimePow (10499 + 1) = 1336 :=
  checkQList_map 10459 1332 4 10499 pp1332 rfl rfl qStep1328.2 (by decide +kernel)
private theorem qStep1336 : (List.range' 1336 4).map q = pp1336 ∧ Nat.count IsPrimePow (10531 + 1) = 1340 :=
  checkQList_map 10499 1336 4 10531 pp1336 rfl rfl qStep1332.2 (by decide +kernel)
private theorem qStep1340 : (List.range' 1340 4).map q = pp1340 ∧ Nat.count IsPrimePow (10597 + 1) = 1344 :=
  checkQList_map 10531 1340 4 10597 pp1340 rfl rfl qStep1336.2 (by decide +kernel)
private theorem qStep1344 : (List.range' 1344 4).map q = pp1344 ∧ Nat.count IsPrimePow (10613 + 1) = 1348 :=
  checkQList_map 10597 1344 4 10613 pp1344 rfl rfl qStep1340.2 (by decide +kernel)
private theorem qStep1348 : (List.range' 1348 4).map q = pp1348 ∧ Nat.count IsPrimePow (10651 + 1) = 1352 :=
  checkQList_map 10613 1348 4 10651 pp1348 rfl rfl qStep1344.2 (by decide +kernel)
private theorem qStep1352 : (List.range' 1352 4).map q = pp1352 ∧ Nat.count IsPrimePow (10687 + 1) = 1356 :=
  checkQList_map 10651 1352 4 10687 pp1352 rfl rfl qStep1348.2 (by decide +kernel)
private theorem qStep1356 : (List.range' 1356 4).map q = pp1356 ∧ Nat.count IsPrimePow (10723 + 1) = 1360 :=
  checkQList_map 10687 1356 4 10723 pp1356 rfl rfl qStep1352.2 (by decide +kernel)
private theorem qStep1360 : (List.range' 1360 3).map q = pp1360 ∧ Nat.count IsPrimePow (10739 + 1) = 1363 :=
  checkQList_map 10723 1360 3 10739 pp1360 rfl rfl qStep1356.2 (by decide +kernel)
private theorem qStep1363 : (List.range' 1363 3).map q = pp1363 ∧ Nat.count IsPrimePow (10781 + 1) = 1366 :=
  checkQList_map 10739 1363 3 10781 pp1363 rfl rfl qStep1360.2 (by decide +kernel)
private theorem qStep1366 : (List.range' 1366 3).map q = pp1366 ∧ Nat.count IsPrimePow (10831 + 1) = 1369 :=
  checkQList_map 10781 1366 3 10831 pp1366 rfl rfl qStep1363.2 (by decide +kernel)
private theorem qStep1369 : (List.range' 1369 3).map q = pp1369 ∧ Nat.count IsPrimePow (10853 + 1) = 1372 :=
  checkQList_map 10831 1369 3 10853 pp1369 rfl rfl qStep1366.2 (by decide +kernel)
private theorem qStep1372 : (List.range' 1372 3).map q = pp1372 ∧ Nat.count IsPrimePow (10867 + 1) = 1375 :=
  checkQList_map 10853 1372 3 10867 pp1372 rfl rfl qStep1369.2 (by decide +kernel)
private theorem qStep1375 : (List.range' 1375 3).map q = pp1375 ∧ Nat.count IsPrimePow (10891 + 1) = 1378 :=
  checkQList_map 10867 1375 3 10891 pp1375 rfl rfl qStep1372.2 (by decide +kernel)
private theorem qStep1378 : (List.range' 1378 3).map q = pp1378 ∧ Nat.count IsPrimePow (10937 + 1) = 1381 :=
  checkQList_map 10891 1378 3 10937 pp1378 rfl rfl qStep1375.2 (by decide +kernel)
private theorem qStep1381 : (List.range' 1381 3).map q = pp1381 ∧ Nat.count IsPrimePow (10957 + 1) = 1384 :=
  checkQList_map 10937 1381 3 10957 pp1381 rfl rfl qStep1378.2 (by decide +kernel)
private theorem qStep1384 : (List.range' 1384 3).map q = pp1384 ∧ Nat.count IsPrimePow (10987 + 1) = 1387 :=
  checkQList_map 10957 1384 3 10987 pp1384 rfl rfl qStep1381.2 (by decide +kernel)
private theorem qStep1387 : (List.range' 1387 3).map q = pp1387 ∧ Nat.count IsPrimePow (11027 + 1) = 1390 :=
  checkQList_map 10987 1387 3 11027 pp1387 rfl rfl qStep1384.2 (by decide +kernel)
private theorem qStep1390 : (List.range' 1390 2).map q = pp1390 ∧ Nat.count IsPrimePow (11057 + 1) = 1392 :=
  checkQList_map 11027 1390 2 11057 pp1390 rfl rfl qStep1387.2 (by decide +kernel)
private theorem qStep1392 : (List.range' 1392 2).map q = pp1392 ∧ Nat.count IsPrimePow (11069 + 1) = 1394 :=
  checkQList_map 11057 1392 2 11069 pp1392 rfl rfl qStep1390.2 (by decide +kernel)
private theorem qStep1394 : (List.range' 1394 2).map q = pp1394 ∧ Nat.count IsPrimePow (11083 + 1) = 1396 :=
  checkQList_map 11069 1394 2 11083 pp1394 rfl rfl qStep1392.2 (by decide +kernel)
private theorem qStep1396 : (List.range' 1396 2).map q = pp1396 ∧ Nat.count IsPrimePow (11093 + 1) = 1398 :=
  checkQList_map 11083 1396 2 11093 pp1396 rfl rfl qStep1394.2 (by decide +kernel)
private theorem qStep1398 : (List.range' 1398 2).map q = pp1398 ∧ Nat.count IsPrimePow (11117 + 1) = 1400 :=
  checkQList_map 11093 1398 2 11117 pp1398 rfl rfl qStep1396.2 (by decide +kernel)
private theorem qStep1400 : (List.range' 1400 2).map q = pp1400 ∧ Nat.count IsPrimePow (11131 + 1) = 1402 :=
  checkQList_map 11117 1400 2 11131 pp1400 rfl rfl qStep1398.2 (by decide +kernel)
private theorem qStep1402 : (List.range' 1402 2).map q = pp1402 ∧ Nat.count IsPrimePow (11159 + 1) = 1404 :=
  checkQList_map 11131 1402 2 11159 pp1402 rfl rfl qStep1400.2 (by decide +kernel)
private theorem qStep1404 : (List.range' 1404 2).map q = pp1404 ∧ Nat.count IsPrimePow (11171 + 1) = 1406 :=
  checkQList_map 11159 1404 2 11171 pp1404 rfl rfl qStep1402.2 (by decide +kernel)
private theorem qStep1406 : (List.range' 1406 2).map q = pp1406 ∧ Nat.count IsPrimePow (11177 + 1) = 1408 :=
  checkQList_map 11171 1406 2 11177 pp1406 rfl rfl qStep1404.2 (by decide +kernel)
private theorem qStep1408 : (List.range' 1408 2).map q = pp1408 ∧ Nat.count IsPrimePow (11213 + 1) = 1410 :=
  checkQList_map 11177 1408 2 11213 pp1408 rfl rfl qStep1406.2 (by decide +kernel)
private theorem qStep1410 : (List.range' 1410 2).map q = pp1410 ∧ Nat.count IsPrimePow (11243 + 1) = 1412 :=
  checkQList_map 11213 1410 2 11243 pp1410 rfl rfl qStep1408.2 (by decide +kernel)
private theorem qStep1412 : (List.range' 1412 2).map q = pp1412 ∧ Nat.count IsPrimePow (11257 + 1) = 1414 :=
  checkQList_map 11243 1412 2 11257 pp1412 rfl rfl qStep1410.2 (by decide +kernel)
private theorem qStep1414 : (List.range' 1414 1).map q = pp1414 ∧ Nat.count IsPrimePow (11261 + 1) = 1415 :=
  checkQList_map 11257 1414 1 11261 pp1414 rfl rfl qStep1412.2 (by decide +kernel)
private theorem qStep1415 : (List.range' 1415 1).map q = pp1415 ∧ Nat.count IsPrimePow (11273 + 1) = 1416 :=
  checkQList_map 11261 1415 1 11273 pp1415 rfl rfl qStep1414.2 (by decide +kernel)
private theorem qStep1416 : (List.range' 1416 1).map q = pp1416 ∧ Nat.count IsPrimePow (11279 + 1) = 1417 :=
  checkQList_map 11273 1416 1 11279 pp1416 rfl rfl qStep1415.2 (by decide +kernel)
private theorem qStep1417 : (List.range' 1417 1).map q = pp1417 ∧ Nat.count IsPrimePow (11287 + 1) = 1418 :=
  checkQList_map 11279 1417 1 11287 pp1417 rfl rfl qStep1416.2 (by decide +kernel)
private theorem qStep1418 : (List.range' 1418 1).map q = pp1418 ∧ Nat.count IsPrimePow (11299 + 1) = 1419 :=
  checkQList_map 11287 1418 1 11299 pp1418 rfl rfl qStep1417.2 (by decide +kernel)
private theorem qStep1419 : (List.range' 1419 1).map q = pp1419 ∧ Nat.count IsPrimePow (11311 + 1) = 1420 :=
  checkQList_map 11299 1419 1 11311 pp1419 rfl rfl qStep1418.2 (by decide +kernel)
private theorem qStep1420 : (List.range' 1420 1).map q = pp1420 ∧ Nat.count IsPrimePow (11317 + 1) = 1421 :=
  checkQList_map 11311 1420 1 11317 pp1420 rfl rfl qStep1419.2 (by decide +kernel)
private theorem qStep1421 : (List.range' 1421 1).map q = pp1421 ∧ Nat.count IsPrimePow (11321 + 1) = 1422 :=
  checkQList_map 11317 1421 1 11321 pp1421 rfl rfl qStep1420.2 (by decide +kernel)
private theorem qStep1422 : (List.range' 1422 1).map q = pp1422 ∧ Nat.count IsPrimePow (11329 + 1) = 1423 :=
  checkQList_map 11321 1422 1 11329 pp1422 rfl rfl qStep1421.2 (by decide +kernel)
private theorem qStep1423 : (List.range' 1423 1).map q = pp1423 ∧ Nat.count IsPrimePow (11351 + 1) = 1424 :=
  checkQList_map 11329 1423 1 11351 pp1423 rfl rfl qStep1422.2 (by decide +kernel)
private theorem qStep1424 : (List.range' 1424 1).map q = pp1424 ∧ Nat.count IsPrimePow (11353 + 1) = 1425 :=
  checkQList_map 11351 1424 1 11353 pp1424 rfl rfl qStep1423.2 (by decide +kernel)
private theorem qStep1425 : (List.range' 1425 1).map q = pp1425 ∧ Nat.count IsPrimePow (11369 + 1) = 1426 :=
  checkQList_map 11353 1425 1 11369 pp1425 rfl rfl qStep1424.2 (by decide +kernel)
private theorem qStep1426 : (List.range' 1426 1).map q = pp1426 ∧ Nat.count IsPrimePow (11383 + 1) = 1427 :=
  checkQList_map 11369 1426 1 11383 pp1426 rfl rfl qStep1425.2 (by decide +kernel)
private theorem qStep1427 : (List.range' 1427 1).map q = pp1427 ∧ Nat.count IsPrimePow (11393 + 1) = 1428 :=
  checkQList_map 11383 1427 1 11393 pp1427 rfl rfl qStep1426.2 (by decide +kernel)
private theorem qStep1428 : (List.range' 1428 1).map q = pp1428 ∧ Nat.count IsPrimePow (11399 + 1) = 1429 :=
  checkQList_map 11393 1428 1 11399 pp1428 rfl rfl qStep1427.2 (by decide +kernel)
private theorem qStep1429 : (List.range' 1429 1).map q = pp1429 ∧ Nat.count IsPrimePow (11411 + 1) = 1430 :=
  checkQList_map 11399 1429 1 11411 pp1429 rfl rfl qStep1428.2 (by decide +kernel)
private theorem qStep1430 : (List.range' 1430 1).map q = pp1430 ∧ Nat.count IsPrimePow (11423 + 1) = 1431 :=
  checkQList_map 11411 1430 1 11423 pp1430 rfl rfl qStep1429.2 (by decide +kernel)
private theorem qStep1431 : (List.range' 1431 1).map q = pp1431 ∧ Nat.count IsPrimePow (11437 + 1) = 1432 :=
  checkQList_map 11423 1431 1 11437 pp1431 rfl rfl qStep1430.2 (by decide +kernel)
private theorem qStep1432 : (List.range' 1432 1).map q = pp1432 ∧ Nat.count IsPrimePow (11443 + 1) = 1433 :=
  checkQList_map 11437 1432 1 11443 pp1432 rfl rfl qStep1431.2 (by decide +kernel)
private theorem qStep1433 : (List.range' 1433 1).map q = pp1433 ∧ Nat.count IsPrimePow (11447 + 1) = 1434 :=
  checkQList_map 11443 1433 1 11447 pp1433 rfl rfl qStep1432.2 (by decide +kernel)
private theorem qStep1434 : (List.range' 1434 1).map q = pp1434 ∧ Nat.count IsPrimePow (11449 + 1) = 1435 :=
  checkQList_map 11447 1434 1 11449 pp1434 rfl rfl qStep1433.2 (by decide +kernel)
private theorem qStep1435 : (List.range' 1435 1).map q = pp1435 ∧ Nat.count IsPrimePow (11467 + 1) = 1436 :=
  checkQList_map 11449 1435 1 11467 pp1435 rfl rfl qStep1434.2 (by decide +kernel)
private theorem qStep1436 : (List.range' 1436 1).map q = pp1436 ∧ Nat.count IsPrimePow (11471 + 1) = 1437 :=
  checkQList_map 11467 1436 1 11471 pp1436 rfl rfl qStep1435.2 (by decide +kernel)
private theorem qStep1437 : (List.range' 1437 1).map q = pp1437 ∧ Nat.count IsPrimePow (11483 + 1) = 1438 :=
  checkQList_map 11471 1437 1 11483 pp1437 rfl rfl qStep1436.2 (by decide +kernel)
private theorem qStep1438 : (List.range' 1438 1).map q = pp1438 ∧ Nat.count IsPrimePow (11489 + 1) = 1439 :=
  checkQList_map 11483 1438 1 11489 pp1438 rfl rfl qStep1437.2 (by decide +kernel)
private theorem qStep1439 : (List.range' 1439 1).map q = pp1439 ∧ Nat.count IsPrimePow (11491 + 1) = 1440 :=
  checkQList_map 11489 1439 1 11491 pp1439 rfl rfl qStep1438.2 (by decide +kernel)
private theorem mapqsJ0 : (List.range' 86 30).map q = qsJ0 :=
  combine (m := 15) (n := 15) qStep86.1 qStep101.1
private theorem mapqsJ1 : (List.range' 116 30).map q = qsJ1 :=
  combine (m := 15) (n := 15) qStep116.1 qStep131.1
private theorem mapqsJ2 : (List.range' 146 30).map q = qsJ2 :=
  combine (m := 15) (n := 15) qStep146.1 qStep161.1
private theorem mapqsJ3 : (List.range' 176 30).map q = qsJ3 :=
  combine (m := 15) (n := 15) qStep176.1 qStep191.1
private theorem mapqsJ4 : (List.range' 206 30).map q = qsJ4 :=
  combine (m := 15) (n := 15) qStep206.1 qStep221.1
private theorem mapqsJ5 : (List.range' 236 30).map q = qsJ5 :=
  combine (m := 15) (n := 15) qStep236.1 qStep251.1
private theorem mapqsJ6 : (List.range' 266 30).map q = qsJ6 :=
  combine (m := 15) (n := 15) qStep266.1 qStep281.1
private theorem mapqsJ7 : (List.range' 296 30).map q = qsJ7 :=
  combine (m := 15) (n := 15) qStep296.1 qStep311.1
private theorem mapqsJ8 : (List.range' 326 30).map q = qsJ8 :=
  combine (m := 15) (n := 15) qStep326.1 qStep341.1
private theorem mapqsJ9 : (List.range' 356 30).map q = qsJ9 :=
  combine (m := 15) (n := 15) qStep356.1 qStep371.1
private theorem mapqsJ10 : (List.range' 386 30).map q = qsJ10 :=
  combine (m := 15) (n := 15) qStep386.1 qStep401.1
private theorem mapqsJ11 : (List.range' 416 30).map q = qsJ11 :=
  combine (m := 15) (n := 15) qStep416.1 qStep431.1
private theorem mapqsJ12 : (List.range' 446 30).map q = qsJ12 :=
  combine (m := 15) (n := 15) qStep446.1 qStep461.1
private theorem mapqsJ13 : (List.range' 476 30).map q = qsJ13 :=
  combine (m := 15) (n := 15) qStep476.1 qStep491.1
private theorem mapqsJ14 : (List.range' 506 30).map q = qsJ14 :=
  combine (m := 15) (n := 15) qStep506.1 qStep521.1
private theorem mapqsJ15 : (List.range' 536 30).map q = qsJ15 :=
  combine (m := 15) (n := 15) qStep536.1 qStep551.1
private theorem mapqsJ16 : (List.range' 566 30).map q = qsJ16 :=
  combine (m := 15) (n := 15) qStep566.1 qStep581.1
private theorem mapqsJ17 : (List.range' 596 30).map q = qsJ17 :=
  combine (m := 15) (n := 15) qStep596.1 qStep611.1
private theorem mapqsJ18 : (List.range' 626 30).map q = qsJ18 :=
  combine (m := 15) (n := 15) qStep626.1 qStep641.1
private theorem mapqsJ19 : (List.range' 656 30).map q = qsJ19 :=
  combine (m := 15) (n := 15) qStep656.1 qStep671.1
private theorem mapqsJ20 : (List.range' 686 30).map q = qsJ20 :=
  combine (m := 15) (n := 15) qStep686.1 qStep701.1
private theorem mapqsJ21 : (List.range' 716 30).map q = qsJ21 :=
  combine (m := 15) (n := 15) qStep716.1 qStep731.1
private theorem mapqsJ22 : (List.range' 746 30).map q = qsJ22 :=
  combine (m := 15) (n := 15) qStep746.1 qStep761.1
private theorem mapqsJ23 : (List.range' 776 30).map q = qsJ23 :=
  combine (m := 15) (n := 15) qStep776.1 qStep791.1
private theorem mapqsJ24 : (List.range' 806 30).map q = qsJ24 :=
  combine (m := 15) (n := 15) qStep806.1 qStep821.1
private theorem mapqsJ25 : (List.range' 836 30).map q = qsJ25 :=
  combine (m := 15) (n := 15) qStep836.1 qStep851.1
private theorem mapqsJ26 : (List.range' 866 30).map q = qsJ26 :=
  combine (m := 15) (n := 15) qStep866.1 qStep881.1
private theorem mapqsJ27 : (List.range' 896 30).map q = qsJ27 :=
  combine (m := 15) (n := 15) qStep896.1 qStep911.1
private theorem mapqsJ28 : (List.range' 926 30).map q = qsJ28 :=
  combine (m := 15) (n := 15) qStep926.1 qStep941.1
private theorem mapqsJ29 : (List.range' 956 30).map q = qsJ29 :=
  combine (m := 15) (n := 15) qStep956.1 qStep971.1
private theorem mapqsJ30 : (List.range' 986 30).map q = qsJ30 :=
  combine (m := 15) (n := 15) qStep986.1 qStep1001.1
private theorem mapqsJ31 : (List.range' 1016 30).map q = qsJ31 :=
  combine (m := 15) (n := 15) qStep1016.1 qStep1031.1
private theorem mapqsJ32 : (List.range' 1046 30).map q = qsJ32 :=
  combine (m := 15) (n := 15) qStep1046.1 qStep1061.1
private theorem mapqsJ33 : (List.range' 1076 30).map q = qsJ33 :=
  combine (m := 15) (n := 15) qStep1076.1 qStep1091.1
private theorem mapqsJ34 : (List.range' 1106 28).map q = qsJ34 :=
  combine (m := 15) (n := 13) qStep1106.1 qStep1121.1
private theorem mapqsJ35 : (List.range' 1134 24).map q = qsJ35 :=
  combine (m := 12) (n := 12) qStep1134.1 qStep1146.1
private theorem mapqsJ36 : (List.range' 1158 24).map q = qsJ36 :=
  combine (m := 12) (n := 12) qStep1158.1 qStep1170.1
private theorem mapqsJ37 : (List.range' 86 60).map q = qsJ37 :=
  combine (m := 30) (n := 30) mapqsJ0 mapqsJ1
private theorem mapqsJ38 : (List.range' 146 60).map q = qsJ38 :=
  combine (m := 30) (n := 30) mapqsJ2 mapqsJ3
private theorem mapqsJ39 : (List.range' 206 60).map q = qsJ39 :=
  combine (m := 30) (n := 30) mapqsJ4 mapqsJ5
private theorem mapqsJ40 : (List.range' 266 60).map q = qsJ40 :=
  combine (m := 30) (n := 30) mapqsJ6 mapqsJ7
private theorem mapqsJ41 : (List.range' 326 60).map q = qsJ41 :=
  combine (m := 30) (n := 30) mapqsJ8 mapqsJ9
private theorem mapqsJ42 : (List.range' 386 60).map q = qsJ42 :=
  combine (m := 30) (n := 30) mapqsJ10 mapqsJ11
private theorem mapqsJ43 : (List.range' 446 60).map q = qsJ43 :=
  combine (m := 30) (n := 30) mapqsJ12 mapqsJ13
private theorem mapqsJ44 : (List.range' 506 60).map q = qsJ44 :=
  combine (m := 30) (n := 30) mapqsJ14 mapqsJ15
private theorem mapqsJ45 : (List.range' 566 60).map q = qsJ45 :=
  combine (m := 30) (n := 30) mapqsJ16 mapqsJ17
private theorem mapqsJ46 : (List.range' 626 60).map q = qsJ46 :=
  combine (m := 30) (n := 30) mapqsJ18 mapqsJ19
private theorem mapqsJ47 : (List.range' 686 60).map q = qsJ47 :=
  combine (m := 30) (n := 30) mapqsJ20 mapqsJ21
private theorem mapqsJ48 : (List.range' 746 60).map q = qsJ48 :=
  combine (m := 30) (n := 30) mapqsJ22 mapqsJ23
private theorem mapqsJ49 : (List.range' 806 60).map q = qsJ49 :=
  combine (m := 30) (n := 30) mapqsJ24 mapqsJ25
private theorem mapqsJ50 : (List.range' 866 60).map q = qsJ50 :=
  combine (m := 30) (n := 30) mapqsJ26 mapqsJ27
private theorem mapqsJ51 : (List.range' 926 60).map q = qsJ51 :=
  combine (m := 30) (n := 30) mapqsJ28 mapqsJ29
private theorem mapqsJ52 : (List.range' 986 60).map q = qsJ52 :=
  combine (m := 30) (n := 30) mapqsJ30 mapqsJ31
private theorem mapqsJ53 : (List.range' 1046 60).map q = qsJ53 :=
  combine (m := 30) (n := 30) mapqsJ32 mapqsJ33
private theorem mapqsJ54 : (List.range' 1106 52).map q = qsJ54 :=
  combine (m := 28) (n := 24) mapqsJ34 mapqsJ35
private theorem mapqsJ55 : (List.range' 86 120).map q = qsJ55 :=
  combine (m := 60) (n := 60) mapqsJ37 mapqsJ38
private theorem mapqsJ56 : (List.range' 206 120).map q = qsJ56 :=
  combine (m := 60) (n := 60) mapqsJ39 mapqsJ40
private theorem mapqsJ57 : (List.range' 326 120).map q = qsJ57 :=
  combine (m := 60) (n := 60) mapqsJ41 mapqsJ42
private theorem mapqsJ58 : (List.range' 446 120).map q = qsJ58 :=
  combine (m := 60) (n := 60) mapqsJ43 mapqsJ44
private theorem mapqsJ59 : (List.range' 566 120).map q = qsJ59 :=
  combine (m := 60) (n := 60) mapqsJ45 mapqsJ46
private theorem mapqsJ60 : (List.range' 686 120).map q = qsJ60 :=
  combine (m := 60) (n := 60) mapqsJ47 mapqsJ48
private theorem mapqsJ61 : (List.range' 806 120).map q = qsJ61 :=
  combine (m := 60) (n := 60) mapqsJ49 mapqsJ50
private theorem mapqsJ62 : (List.range' 926 120).map q = qsJ62 :=
  combine (m := 60) (n := 60) mapqsJ51 mapqsJ52
private theorem mapqsJ63 : (List.range' 1046 112).map q = qsJ63 :=
  combine (m := 60) (n := 52) mapqsJ53 mapqsJ54
private theorem mapqsJ64 : (List.range' 86 240).map q = qsJ64 :=
  combine (m := 120) (n := 120) mapqsJ55 mapqsJ56
private theorem mapqsJ65 : (List.range' 326 240).map q = qsJ65 :=
  combine (m := 120) (n := 120) mapqsJ57 mapqsJ58
private theorem mapqsJ66 : (List.range' 566 240).map q = qsJ66 :=
  combine (m := 120) (n := 120) mapqsJ59 mapqsJ60
private theorem mapqsJ67 : (List.range' 806 240).map q = qsJ67 :=
  combine (m := 120) (n := 120) mapqsJ61 mapqsJ62
private theorem mapqsJ68 : (List.range' 1046 136).map q = qsJ68 :=
  combine (m := 112) (n := 24) mapqsJ63 mapqsJ36
private theorem mapqsJ69 : (List.range' 86 480).map q = qsJ69 :=
  combine (m := 240) (n := 240) mapqsJ64 mapqsJ65
private theorem mapqsJ70 : (List.range' 566 480).map q = qsJ70 :=
  combine (m := 240) (n := 240) mapqsJ66 mapqsJ67
private theorem mapqsJ71 : (List.range' 86 960).map q = qsJ71 :=
  combine (m := 480) (n := 480) mapqsJ69 mapqsJ70
private theorem mapqsJ72 : (List.range' 86 1096).map q = qsJ72 :=
  combine (m := 960) (n := 136) mapqsJ71 mapqsJ68
private theorem mapqsJ73 : (List.range' 1182 24).map q = qsJ73 :=
  combine (m := 12) (n := 12) qStep1182.1 qStep1194.1
private theorem mapqsJ74 : (List.range' 1206 19).map q = qsJ74 :=
  combine (m := 10) (n := 9) qStep1206.1 qStep1216.1
private theorem mapqsJ75 : (List.range' 1225 16).map q = qsJ75 :=
  combine (m := 8) (n := 8) qStep1225.1 qStep1233.1
private theorem mapqsJ76 : (List.range' 1241 15).map q = qsJ76 :=
  combine (m := 8) (n := 7) qStep1241.1 qStep1249.1
private theorem mapqsJ77 : (List.range' 1256 14).map q = qsJ77 :=
  combine (m := 7) (n := 7) qStep1256.1 qStep1263.1
private theorem mapqsJ78 : (List.range' 1270 12).map q = qsJ78 :=
  combine (m := 6) (n := 6) qStep1270.1 qStep1276.1
private theorem mapqsJ79 : (List.range' 1282 11).map q = qsJ79 :=
  combine (m := 6) (n := 5) qStep1282.1 qStep1288.1
private theorem mapqsJ80 : (List.range' 1293 10).map q = qsJ80 :=
  combine (m := 5) (n := 5) qStep1293.1 qStep1298.1
private theorem mapqsJ81 : (List.range' 1303 10).map q = qsJ81 :=
  combine (m := 5) (n := 5) qStep1303.1 qStep1308.1
private theorem mapqsJ82 : (List.range' 1313 10).map q = qsJ82 :=
  combine (m := 5) (n := 5) qStep1313.1 qStep1318.1
private theorem mapqsJ83 : (List.range' 1323 9).map q = qsJ83 :=
  combine (m := 5) (n := 4) qStep1323.1 qStep1328.1
private theorem mapqsJ84 : (List.range' 1332 8).map q = qsJ84 :=
  combine (m := 4) (n := 4) qStep1332.1 qStep1336.1
private theorem mapqsJ85 : (List.range' 1340 8).map q = qsJ85 :=
  combine (m := 4) (n := 4) qStep1340.1 qStep1344.1
private theorem mapqsJ86 : (List.range' 1348 8).map q = qsJ86 :=
  combine (m := 4) (n := 4) qStep1348.1 qStep1352.1
private theorem mapqsJ87 : (List.range' 1356 7).map q = qsJ87 :=
  combine (m := 4) (n := 3) qStep1356.1 qStep1360.1
private theorem mapqsJ88 : (List.range' 1363 6).map q = qsJ88 :=
  combine (m := 3) (n := 3) qStep1363.1 qStep1366.1
private theorem mapqsJ89 : (List.range' 1369 6).map q = qsJ89 :=
  combine (m := 3) (n := 3) qStep1369.1 qStep1372.1
private theorem mapqsJ90 : (List.range' 1182 43).map q = qsJ90 :=
  combine (m := 24) (n := 19) mapqsJ73 mapqsJ74
private theorem mapqsJ91 : (List.range' 1225 31).map q = qsJ91 :=
  combine (m := 16) (n := 15) mapqsJ75 mapqsJ76
private theorem mapqsJ92 : (List.range' 1256 26).map q = qsJ92 :=
  combine (m := 14) (n := 12) mapqsJ77 mapqsJ78
private theorem mapqsJ93 : (List.range' 1282 21).map q = qsJ93 :=
  combine (m := 11) (n := 10) mapqsJ79 mapqsJ80
private theorem mapqsJ94 : (List.range' 1303 20).map q = qsJ94 :=
  combine (m := 10) (n := 10) mapqsJ81 mapqsJ82
private theorem mapqsJ95 : (List.range' 1323 17).map q = qsJ95 :=
  combine (m := 9) (n := 8) mapqsJ83 mapqsJ84
private theorem mapqsJ96 : (List.range' 1340 16).map q = qsJ96 :=
  combine (m := 8) (n := 8) mapqsJ85 mapqsJ86
private theorem mapqsJ97 : (List.range' 1356 13).map q = qsJ97 :=
  combine (m := 7) (n := 6) mapqsJ87 mapqsJ88
private theorem mapqsJ98 : (List.range' 1369 9).map q = qsJ98 :=
  combine (m := 6) (n := 3) mapqsJ89 qStep1375.1
private theorem mapqsJ99 : (List.range' 1182 74).map q = qsJ99 :=
  combine (m := 43) (n := 31) mapqsJ90 mapqsJ91
private theorem mapqsJ100 : (List.range' 1256 47).map q = qsJ100 :=
  combine (m := 26) (n := 21) mapqsJ92 mapqsJ93
private theorem mapqsJ101 : (List.range' 1303 37).map q = qsJ101 :=
  combine (m := 20) (n := 17) mapqsJ94 mapqsJ95
private theorem mapqsJ102 : (List.range' 1340 29).map q = qsJ102 :=
  combine (m := 16) (n := 13) mapqsJ96 mapqsJ97
private theorem mapqsJ103 : (List.range' 1182 121).map q = qsJ103 :=
  combine (m := 74) (n := 47) mapqsJ99 mapqsJ100
private theorem mapqsJ104 : (List.range' 1303 66).map q = qsJ104 :=
  combine (m := 37) (n := 29) mapqsJ101 mapqsJ102
private theorem mapqsJ105 : (List.range' 1182 187).map q = qsJ105 :=
  combine (m := 121) (n := 66) mapqsJ103 mapqsJ104
private theorem mapqsJ106 : (List.range' 1182 196).map q = qsJ106 :=
  combine (m := 187) (n := 9) mapqsJ105 mapqsJ98
private theorem mapqsJ107 : (List.range' 1378 6).map q = qsJ107 :=
  combine (m := 3) (n := 3) qStep1378.1 qStep1381.1
private theorem mapqsJ108 : (List.range' 1384 6).map q = qsJ108 :=
  combine (m := 3) (n := 3) qStep1384.1 qStep1387.1
private theorem mapqsJ109 : (List.range' 1390 4).map q = qsJ109 :=
  combine (m := 2) (n := 2) qStep1390.1 qStep1392.1
private theorem mapqsJ110 : (List.range' 1394 4).map q = qsJ110 :=
  combine (m := 2) (n := 2) qStep1394.1 qStep1396.1
private theorem mapqsJ111 : (List.range' 1398 4).map q = qsJ111 :=
  combine (m := 2) (n := 2) qStep1398.1 qStep1400.1
private theorem mapqsJ112 : (List.range' 1402 4).map q = qsJ112 :=
  combine (m := 2) (n := 2) qStep1402.1 qStep1404.1
private theorem mapqsJ113 : (List.range' 1406 4).map q = qsJ113 :=
  combine (m := 2) (n := 2) qStep1406.1 qStep1408.1
private theorem mapqsJ114 : (List.range' 1410 4).map q = qsJ114 :=
  combine (m := 2) (n := 2) qStep1410.1 qStep1412.1
private theorem mapqsJ115 : (List.range' 1414 2).map q = qsJ115 :=
  combine (m := 1) (n := 1) qStep1414.1 qStep1415.1
private theorem mapqsJ116 : (List.range' 1416 2).map q = qsJ116 :=
  combine (m := 1) (n := 1) qStep1416.1 qStep1417.1
private theorem mapqsJ117 : (List.range' 1418 2).map q = qsJ117 :=
  combine (m := 1) (n := 1) qStep1418.1 qStep1419.1
private theorem mapqsJ118 : (List.range' 1420 2).map q = qsJ118 :=
  combine (m := 1) (n := 1) qStep1420.1 qStep1421.1
private theorem mapqsJ119 : (List.range' 1422 2).map q = qsJ119 :=
  combine (m := 1) (n := 1) qStep1422.1 qStep1423.1
private theorem mapqsJ120 : (List.range' 1424 2).map q = qsJ120 :=
  combine (m := 1) (n := 1) qStep1424.1 qStep1425.1
private theorem mapqsJ121 : (List.range' 1426 2).map q = qsJ121 :=
  combine (m := 1) (n := 1) qStep1426.1 qStep1427.1
private theorem mapqsJ122 : (List.range' 1428 2).map q = qsJ122 :=
  combine (m := 1) (n := 1) qStep1428.1 qStep1429.1
private theorem mapqsJ123 : (List.range' 1430 2).map q = qsJ123 :=
  combine (m := 1) (n := 1) qStep1430.1 qStep1431.1
private theorem mapqsJ124 : (List.range' 1432 2).map q = qsJ124 :=
  combine (m := 1) (n := 1) qStep1432.1 qStep1433.1
private theorem mapqsJ125 : (List.range' 1434 2).map q = qsJ125 :=
  combine (m := 1) (n := 1) qStep1434.1 qStep1435.1
private theorem mapqsJ126 : (List.range' 1436 2).map q = qsJ126 :=
  combine (m := 1) (n := 1) qStep1436.1 qStep1437.1
private theorem mapqsJ127 : (List.range' 1438 2).map q = qsJ127 :=
  combine (m := 1) (n := 1) qStep1438.1 qStep1439.1
private theorem mapqsJ128 : (List.range' 1378 12).map q = qsJ128 :=
  combine (m := 6) (n := 6) mapqsJ107 mapqsJ108
private theorem mapqsJ129 : (List.range' 1390 8).map q = qsJ129 :=
  combine (m := 4) (n := 4) mapqsJ109 mapqsJ110
private theorem mapqsJ130 : (List.range' 1398 8).map q = qsJ130 :=
  combine (m := 4) (n := 4) mapqsJ111 mapqsJ112
private theorem mapqsJ131 : (List.range' 1406 8).map q = qsJ131 :=
  combine (m := 4) (n := 4) mapqsJ113 mapqsJ114
private theorem mapqsJ132 : (List.range' 1414 4).map q = qsJ132 :=
  combine (m := 2) (n := 2) mapqsJ115 mapqsJ116
private theorem mapqsJ133 : (List.range' 1418 4).map q = qsJ133 :=
  combine (m := 2) (n := 2) mapqsJ117 mapqsJ118
private theorem mapqsJ134 : (List.range' 1422 4).map q = qsJ134 :=
  combine (m := 2) (n := 2) mapqsJ119 mapqsJ120
private theorem mapqsJ135 : (List.range' 1426 4).map q = qsJ135 :=
  combine (m := 2) (n := 2) mapqsJ121 mapqsJ122
private theorem mapqsJ136 : (List.range' 1430 4).map q = qsJ136 :=
  combine (m := 2) (n := 2) mapqsJ123 mapqsJ124
private theorem mapqsJ137 : (List.range' 1434 4).map q = qsJ137 :=
  combine (m := 2) (n := 2) mapqsJ125 mapqsJ126
private theorem mapqsJ138 : (List.range' 1378 20).map q = qsJ138 :=
  combine (m := 12) (n := 8) mapqsJ128 mapqsJ129
private theorem mapqsJ139 : (List.range' 1398 16).map q = qsJ139 :=
  combine (m := 8) (n := 8) mapqsJ130 mapqsJ131
private theorem mapqsJ140 : (List.range' 1414 8).map q = qsJ140 :=
  combine (m := 4) (n := 4) mapqsJ132 mapqsJ133
private theorem mapqsJ141 : (List.range' 1422 8).map q = qsJ141 :=
  combine (m := 4) (n := 4) mapqsJ134 mapqsJ135
private theorem mapqsJ142 : (List.range' 1430 8).map q = qsJ142 :=
  combine (m := 4) (n := 4) mapqsJ136 mapqsJ137
private theorem mapqsJ143 : (List.range' 1378 36).map q = qsJ143 :=
  combine (m := 20) (n := 16) mapqsJ138 mapqsJ139
private theorem mapqsJ144 : (List.range' 1414 16).map q = qsJ144 :=
  combine (m := 8) (n := 8) mapqsJ140 mapqsJ141
private theorem mapqsJ145 : (List.range' 1430 10).map q = qsJ145 :=
  combine (m := 8) (n := 2) mapqsJ142 mapqsJ127
private theorem mapqsJ146 : (List.range' 1378 52).map q = qsJ146 :=
  combine (m := 36) (n := 16) mapqsJ143 mapqsJ144
private theorem mapqsJ147 : (List.range' 1378 62).map q = qsJ147 :=
  combine (m := 52) (n := 10) mapqsJ146 mapqsJ145

end PrimeTablesJ
open PrimeTablesJ

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a380414_R2_H3_R1_H4_R1.H1 :=
  combine (a := 86) (m := 1292) (n := 62)
    (combine (m := 1096) (n := 196) mapqsJ72 mapqsJ106) mapqsJ147
